"""Shared exact definitions: the ML-KEM parameters and the maps of Section 2.2. No floating point here."""
from math import comb

q, n, zeta = 3329, 256, 17
PARAMS = {  # name: (k, eta1, eta2, du, dv), see Table 2
    "ML-KEM-512": (2, 3, 2, 10, 4),
    "ML-KEM-768": (3, 2, 2, 10, 4),
    "ML-KEM-1024": (4, 2, 2, 11, 5),
}

def compress(x, d):
    """Compress_d of FIPS 203: 2^d x / q rounded to the nearest integer (ties up), modulo 2^d."""
    return (((x % q) << d) + q // 2) // q % (1 << d)

def decompress(y, d):
    """Decompress_d of FIPS 203: q y / 2^d rounded to the nearest integer (ties up)."""
    return (q * y + (1 << (d - 1))) >> d

def cen(x):
    """Centred representative of x modulo q, in [-(q-1)/2, (q-1)/2]."""
    x %= q
    return x - q if x > q // 2 else x

def cerr(x, d):
    """Compression error c_d(x): centred representative of Decompress_d(Compress_d(x)) - x."""
    return cen(decompress(compress(x, d), d) - x)

def cbd_counts(eta):
    """The centred binomial law B_eta, as integer counts over the denominator 4^eta."""
    return {x: comb(2 * eta, x + eta) for x in range(-eta, eta + 1)}

def err_counts(d):
    """The law chi_d of c_d(u) for u uniform in Z_q, as integer counts over the denominator q."""
    counts = {}
    for x in range(q):
        counts[cerr(x, d)] = counts.get(cerr(x, d), 0) + 1
    return counts
