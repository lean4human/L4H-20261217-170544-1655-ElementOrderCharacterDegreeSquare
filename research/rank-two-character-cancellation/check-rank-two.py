from collections import Counter


def check(prime, long_exponent, short_exponent, element_exponent):
    long_modulus = prime**long_exponent
    short_modulus = prime**short_exponent
    scale = prime ** (long_exponent - short_exponent)
    check_power = prime ** (element_exponent - 2)
    point = (0, prime ** (short_exponent - element_exponent))

    # In these examples h = 1 + N, with N(a, b) = (scale * b, 0).
    def compose(left, right):
        c, d = left
        u, v = right
        return (c * u % long_modulus, (c * v + d * u) % short_modulus)

    def power(element, exponent):
        result = (1, 0)
        while exponent:
            if exponent % 2:
                result = compose(result, element)
            element = compose(element, element)
            exponent //= 2
        return result

    def apply(element, vector):
        c, d = element
        a, b = vector
        return ((c * a + d * scale * b) % long_modulus, c * b % short_modulus)

    centralizer_order = sum(
        1 for c in range(1, long_modulus, prime) for d in range(short_modulus)
    )
    assert centralizer_order == prime ** (long_exponent + short_exponent - 1)

    shifts = {
        apply(power((1 + prime * c, prime * d), check_power), point)
        for c in range(prime)
        for d in range(prime)
    }
    expected = {
        (a * prime ** (long_exponent - 1),
         (point[1] + b * prime ** (short_exponent - 1)) % short_modulus)
        for a in range(prime)
        for b in range(prime)
    }
    assert shifts == expected

    # The character from the first coordinate is primitive on the fixed line.
    frequencies = Counter(a // prime ** (long_exponent - 1) for a, _ in shifts)
    assert frequencies == {residue: prime for residue in range(prime)}
    print(
        f"p,r,s,e={prime},{long_exponent},{short_exponent},{element_exponent} "
        f"S={centralizer_order} orbit={len(shifts)} "
        f"root multiplicities={sorted(frequencies.values())}"
    )


for parameters in [(3, 4, 2, 2), (3, 3, 3, 2), (3, 5, 3, 3), (3, 4, 4, 3)]:
    check(*parameters)
