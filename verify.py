from itertools import combinations, product


def reply(label, visible):
    if label == 0:
        return None
    if visible == 0:
        return 1
    if visible == label:
        return 0
    return None


def experiment(labels):
    n = len(labels)
    views = [tuple(j for j in range(n) if j != i) for i in range(n)]
    wins = wrong = silent = shared = 0
    correct = [0] * n
    for x in product((0, 1), repeat=n):
        guesses = []
        for i, others in enumerate(views):
            visible = 0
            for j in others:
                if x[j]:
                    visible ^= labels[j]
            b = reply(labels[i], visible)
            if b is not None:
                guesses.append((i, b))
        if not guesses:
            silent += 1
        elif any(x[i] != b for i, b in guesses):
            wrong += 1
        else:
            wins += 1
            shared += len(guesses) > 1
            for i, _ in guesses:
                correct[i] += 1
    assert wins + wrong + silent == 2**n
    return wins, wrong, silent, shared, tuple(correct)


def smallest_cover(n):
    words = range(2**n)
    balls = [{x} | {x ^ (1 << i) for i in range(n)} for x in words]
    for k in range(1, 2**n + 1):
        for centers in combinations(words, k):
            if len(set().union(*(balls[x] for x in centers))) == len(words):
                return k


def main():
    for n in (3, 4):
        k = smallest_cover(n)
        assert k == 2 ** (n - 2)
        print(f"n={n}: minimum cover {k}, optimum {2**n - k}/{2**n}")
    print("labels | wins | wrong | silent | multiple correct on wins | wins by player")
    base = tuple(range(1, 8))
    for q in (None, *range(16)):
        labels = base if q is None else base + (q,)
        w, e, p, b, by_player = experiment(labels)
        if q is None:
            assert (w, e, p, b) == (112, 16, 0, 0)
        elif q == 0:
            assert (w, e, p, b) == (224, 32, 0, 0) and by_player[-1] == 0
        elif q <= 7:
            assert (w, e, p, b) == (224, 32, 0, 32) and by_player == (32,) * 8
        else:
            assert (w, e, p, b) == (128, 16, 112, 0)
        print(f"{labels} | {w} | {e} | {p} | {b} | {by_player}")
    for n in (15, 16):
        labels = tuple(range(1, 16)) + ((15,) if n == 16 else ())
        w, e, p, b, by_player = experiment(labels)
        assert e == 2**n // 16 and w == 15 * e and p == 0
        assert by_player == (e,) * n
        print(f"n={n}: {w}/{2**n} wins, {e} losses, {b} shared wins")


if __name__ == "__main__":
    main()
