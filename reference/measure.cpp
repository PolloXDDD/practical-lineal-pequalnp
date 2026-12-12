// Linux benchmark helper. Fork after the large Python harness has been replaced
// by this tiny process, so the child does not inherit the harness's RSS peak.
#include <cerrno>
#include <chrono>
#include <cstdio>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

static long long micros(timeval t) {
    return 1000000LL * t.tv_sec + t.tv_usec;
}

int main(int argc, char** argv) {
    if (argc < 2) return 3;
    using Clock = std::chrono::steady_clock;
    const auto start = Clock::now();
    const auto child = fork();
    if (child < 0) return 3;
    if (child == 0) {
        execvp(argv[1], argv + 1);
        _exit(127);
    }
    int status = 0;
    rusage usage{};
    while (wait4(child, &status, 0, &usage) < 0)
        if (errno != EINTR) return 3;
    const auto elapsed = Clock::now() - start;
    if (!WIFEXITED(status) || WEXITSTATUS(status)) return 3;
    auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(elapsed).count();
    std::fprintf(stderr, "%lld %lld %lld %ld\n", static_cast<long long>(ns),
                 micros(usage.ru_utime), micros(usage.ru_stime), usage.ru_maxrss);
}
