// Postfix tree resolution for the projected q-Horn solver.
#include "../../reference/dimacs.hpp"
#include <algorithm>
#include <cstddef>
#include <deque>
#include <iostream>
#include <iterator>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace grammar {
using I = std::size_t;
using L = reference::Literal;
using Row = std::vector<L>;
using Rows = std::vector<Row>;
using Links = std::vector<std::pair<I,L>>;
using Bytes = std::vector<unsigned char>;
using Indices = std::vector<I>;
using Proof = std::vector<std::pair<char,L>>;
constexpr I none = std::numeric_limits<I>::max();

I id(L x) { return static_cast<I>(x < 0 ? -x : x); }
I node(L x) { return 2*(id(x)-1) + (x < 0); }
L lit(I u) { L v = static_cast<L>(1 + u/2); return u%2 ? -v : v; }

bool normalize(const Row& c, Indices& seen, I tick, Row& out) {
    for (L x : c) {
        if (seen[node(-x)] == tick) return false;
        if (seen[node(x)] != tick) {
            seen[node(x)] = tick;
            out.push_back(x);
        }
    }
    return true;
}

struct Graph {
    std::vector<std::vector<std::pair<I,I>>> edges;
    explicit Graph(I k) : edges(2*k) {}
    void add(L x, L y, I row=none) {
        edges[node(-x)].emplace_back(node(y), row);
        edges[node(-y)].emplace_back(node(x), row);
    }
    void pairs(const Row& row) {
        L prev = 0;
        for (I i=0; i<row.size(); ++i) {
            const L x = row[i];
            if (prev) add(-prev, -x);
            if (i+1 == row.size()) break;
            edges.emplace_back();
            edges.emplace_back();
            const L curr = static_cast<L>(edges.size()/2);
            add(-x, curr);
            if (prev) add(-prev, curr);
            prev = curr;
        }
    }
    Indices components() const {
        const I n = edges.size();
        Bytes seen(n);
        Indices order;
        std::vector<std::pair<I,I>> stack;
        for (I v=0; v<n; ++v) if (!seen[v]) {
            stack.emplace_back(v,0);
            seen[v] = 1;
            while (!stack.empty()) {
                auto [x,j] = stack.back();
                stack.pop_back();
                if (j == edges[x].size()) order.push_back(x);
                else {
                    stack.emplace_back(x,j+1);
                    const I y = edges[x][j].first;
                    if (!seen[y]) {
                        seen[y] = 1;
                        stack.emplace_back(y,0);
                    }
                }
            }
        }
        Indices comp(n,none), work;
        for (I i=0; i<n; ++i) {
            const I v = order[n-1-i];
            if (comp[v] != none) continue;
            comp[v] = i;
            work.push_back(v);
            while (!work.empty()) {
                const I x = work.back();
                work.pop_back();
                for (auto e : edges[x^1]) {
                    const I y = e.first^1;
                    if (comp[y] == none) {
                        comp[y] = i;
                        work.push_back(y);
                    }
                }
            }
        }
        return comp;
    }
    Links path(L x) const {
        const I s = node(x), t = node(-x);
        std::vector<std::pair<I,I>> prev(edges.size(), {none,none});
        prev[s] = {s,none};
        Indices q{s};
        for (I i=0; prev[t].first==none; ++i) {
            const I v = q.at(i);
            for (auto [u,row] : edges[v]) if (prev[u].first==none) {
                prev[u] = {v,row};
                q.push_back(u);
            }
        }
        Links path;
        for (I u=t; u!=s; u=prev[u].first) {
            auto [v,row] = prev[u];
            path.emplace_back(row,lit(v));
        }
        std::reverse(path.begin(),path.end());
        for (I i=1; i<path.size(); ++i) if (path[i].second == -path[i-1].second) {
            path.resize(i);  // the unit already refutes the path's first literal
            break;
        }
        return path;
    }
};

struct Part {
    Links tree;
    I root = none;
    L chord = 0;
};

struct Projection {
    I k;
    const Rows& source;
    std::vector<Links> adj;
    Row pure, weight, guards;
    std::vector<Part> parts;
    Rows rows;
    Indices lifts;

    explicit Projection(const reference::Formula& f) :
        k(f.variables), source(f.clauses), adj(source.size()), pure(k+1), weight(2*k) {
        const I m = source.size();
        std::vector<Indices> occ(2*k);
        Indices seen(2*k);
        Rows normal(m);
        Bytes visited(m), edge(k+1), treeEdge(k+1);
        for (I i=0; i<m; ++i) {
            if (!normalize(source[i],seen,i+1,normal[i])) visited[i] = 1;
            else for (L x : normal[i]) occ[node(x)].push_back(i);
        }
        for (I v=1; v<=k; ++v) {
            const L x = static_cast<L>(v);
            const auto &pos = occ[node(x)], &neg = occ[node(-x)];
            if (pos.size()==1 && neg.size()==1) {
                adj[pos[0]].emplace_back(neg[0],x);
                adj[neg[0]].emplace_back(pos[0],-x);
                edge[v] = 1;
            } else if (pos.empty() || neg.empty()) pure[v] = pos.empty() ? -x : x;
        }
        for (I s=0; s<m; ++s) if (!visited[s]) {
            parts.emplace_back();
            auto& part = parts.back();
            part.tree.emplace_back(s,0);
            visited[s] = 1;
            Row out;
            for (I j=0; j<part.tree.size(); ++j) {
                const I v = part.tree[j].first;
                for (auto [u,x] : adj[v]) {
                    if (!visited[u]) {
                        visited[u] = 1;
                        treeEdge[id(x)] = 1;
                        part.tree.emplace_back(u,x);
                    } else if (!treeEdge[id(x)]) {
                        part.root = v;
                        part.chord = x;
                    }
                }
                for (L x : normal[v]) {
                    if (pure[id(x)]) {
                        if (!part.chord) part.root = v;
                    } else if (!edge[id(x)]) out.push_back(x);
                }
            }
            if (part.root==none) {
                Row merged;
                if (normalize(out,seen,m+1+s,merged)) {
                    rows.push_back(std::move(merged));
                    lifts.push_back(parts.size()-1);
                }
            }
        }
        Graph constraints(k);
        for (const auto& c : rows) constraints.pairs(c);
        const auto comp = constraints.components();
        for (I i=0; i<2*k; ++i)
            weight[i] = (comp[i] > comp[i^1]) - (comp[i] < comp[i^1]);
        Bytes chosen(k+1);
        for (const auto& c : rows) {
            I count = 0;
            for (L x : c) if (!weight[node(x)] && !chosen[id(x)]) {
                if (++count > 2) {
                    chosen[id(x)] = 1;
                    guards.push_back(static_cast<L>(id(x)));
                }
            }
        }
    }

    void extend(Row& val) const {
        for (I v=1; v<=k; ++v) if (pure[v]) val[v] = pure[v];
        Bytes seen(source.size());
        for (const Part& p : parts) {
            I root = p.root;
            if (p.chord) val[id(p.chord)] = p.chord;
            if (root==none) {
                for (auto e : p.tree)
                    for (auto a : adj[e.first]) val[id(a.second)] = 0;
                for (auto e : p.tree) {
                    for (L x : source[e.first]) if (val[id(x)]==x) {
                        root = e.first;
                        break;
                    }
                    if (root!=none) break;
                }
                if (root==none) throw std::logic_error("missing root");
            }
            Indices q{root};
            seen[root] = 1;
            for (I j=0; j<q.size(); ++j) {
                const I v = q[j];
                for (auto [u,x] : adj[v]) if (!seen[u] && id(x)!=id(p.chord)) {
                    seen[u] = 1;
                    val[id(x)] = -x;
                    q.push_back(u);
                }
            }
        }
    }

    Row proof(const Row& pins, I empty, const Links& a, const Links& b,
              const Links& fired, Proof& out) const {
        Bytes needed(k+1);
        Row support(k+1);
        auto expand = [&](I r) {
            for (auto [index,pivot] : parts[lifts[r]].tree) {
                out.emplace_back('i',static_cast<L>(index));
                if (pivot) out.emplace_back('r',pivot);
            }
            for (L x : rows[r]) {
                const I v = id(x);
                if (pins[v]) support[v] = x;
                else if (weight[node(x)] < 0) needed[v] = 1;
            }
        };
        if (empty!=none) expand(empty);
        else {
            for (auto path : {&a,&b}) {
                for (I i=0; i<path->size(); ++i) {
                    auto [r,x] = (*path)[i];
                    expand(r);
                    if (i) out.emplace_back('r',x);
                }
            }
            out.emplace_back('r',-a[0].second);
        }
        for (auto it=fired.rbegin(); it!=fired.rend(); ++it) {
            auto [r,x] = *it;
            if (needed[id(x)]) {
                expand(r);
                out.emplace_back('r',-x);
            }
        }
        return support;
    }

    // Return true with a model or false with a conflict clause in support.
    bool trial(const Row& pins, Row& support, Proof& out) const {
        std::deque<I> ready;
        std::vector<Indices> waiting(k+1);
        Indices missing(rows.size());
        Rows output(rows.size());
        for (I r=0; r<rows.size(); ++r) {
            const auto& c = rows[r];
            if (std::any_of(c.begin(),c.end(),[&](L x){return pins[id(x)]==x;})) continue;
            for (L x : c) if (!pins[id(x)]) {
                if (weight[node(x)] < 0) {
                    waiting[id(x)].push_back(r);
                    ++missing[r];
                } else output[r].push_back(x);
            }
            if (!missing[r]) ready.push_back(r);
        }

        Graph binary(k);
        Bytes done(k+1);
        Links fired;
        while (!ready.empty()) {
            I r = ready.front();
            ready.pop_front();
            const auto& h = output[r];
            if (h.empty()) {
                support = proof(pins,r,{},{},fired,out);
                return false;
            }
            const L x = h[0];
            const I v = id(x);
            if (!weight[node(x)]) {
                binary.add(x,h.back(),r);
            } else if (!done[v]) {
                fired.emplace_back(r,x);
                done[v] = 1;
                for (I a : waiting[v]) if (--missing[a]==0) ready.push_back(a);
            }
        }

        const auto comp = binary.components();
        support = pins;
        for (I v=1; v<=k; ++v) if (!pins[v]) {
            const L x = static_cast<L>(v);
            const L w = weight[node(x)];
            if (w) support[v] = w*x*(done[v] ? 1 : -1);
            else {
                const I a = comp[node(x)], b = comp[node(-x)];
                if (a==b) {
                    support = proof(pins,none,binary.path(x),binary.path(-x),fired,out);
                    return false;
                }
                support[v] = a>b ? x : -x;
            }
        }
        extend(support);
        return true;
    }
};

struct Frame {
    I mark, middle;
    Row left;
};

void solve(const reference::Formula& f) {
    Projection p(f);
    Row pins(p.k+1);
    std::vector<Frame> stack;
    Proof out;
    I trials = 0;
    while (true) {
        while (stack.size()<p.guards.size()) {
            L x = p.guards[stack.size()];
            pins[id(x)] = -x;
            stack.push_back({out.size(),0,{}});
        }
        Row rem;
        if (trials!=none) ++trials;  // diagnostic only
        bool sat = p.trial(pins,rem,out);
        auto log = [&](const char* label) {
            std::cout << label << ' ' << p.rows.size() << ' ' << p.guards.size() << ' ' << trials;
        };
        if (sat) {
            log("SAT");
            for (I v=1; v<=p.k; ++v) std::cout << ' ' << rem[v];
            std::cout << '\n';
            return;
        }
        while (!stack.empty()) {
            const L x = p.guards[stack.size()-1];
            const I v = id(x);
            auto& frame = stack.back();
            if (pins[v] < 0 && rem[v]) {
                frame.left = std::move(rem);
                frame.middle = out.size();
                pins[v] = x;
                break;
            }
            if (pins[v]>0) {
                if (!rem[v]) {
                    using D = Proof::difference_type;
                    out.erase(out.begin()+static_cast<D>(frame.mark),
                              out.begin()+static_cast<D>(frame.middle));
                } else {
                    out.emplace_back('r',x);
                    rem[v] = 0;
                    for (I i=1; i<=p.k; ++i)
                        if (frame.left[i] && i!=v) rem[i] = frame.left[i];
                }
            }
            pins[v] = 0;
            stack.pop_back();
        }
        if (stack.empty()) {
            log("UNSAT");
            for (auto [op,arg] : out) std::cout << ' ' << op << arg;
            std::cout << '\n';
            return;
        }
    }
}
}  // namespace grammar

int main(int argc, char** argv) try {
    if (argc==1) {
        const std::string bytes(std::istreambuf_iterator<char>(std::cin), {});
        grammar::solve(reference::parse(bytes));
    } else if (argc==2 && std::string_view(argv[1])=="--batch") {
        std::size_t n;
        while (std::cin >> n) {
            if (n>static_cast<std::size_t>(std::numeric_limits<std::streamsize>::max()) ||
                std::cin.get()!='\n') throw std::runtime_error("bad length");
            std::string bytes(n,' ');
            if (!std::cin.read(bytes.data(),static_cast<std::streamsize>(n)))
                throw std::runtime_error("truncated record");
            grammar::solve(reference::parse(bytes));
        }
        if (!std::cin.eof()) throw std::runtime_error("bad framing");
    } else throw std::runtime_error("usage: grammar [--batch]");
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
