# Works read for the Lean package that the paper does not cite

| Key | Citation | URL / Access | Read depth | Supported claim |
|---|---|---|---|---|
| `klappenecker2003` | Andreas Klappenecker and Martin Roetteler, "Constructions of Mutually Unbiased Bases", `arXiv:quant-ph/0309120v1` (15 September 2003). | https://arxiv.org/abs/quant-ph/0309120 | Full text of the arXiv v1 PDF, 8 pages, read on 28 December 2026 (SHA-256 `b7148d37989e0722cc0c156392ad264ba54ee66b63433a31212ee44504040826`). | Theorem 2 gives the quadratic phases of the $q + 1$ mutually unbiased bases for a power $q$ of an odd prime. At $q = 3$, $a = t + 1$, $b = j$ its vectors are the package's `mubVec3` times $3^{-1/2}$. Example 1 prints these bases. The paragraph before Theorem 2 credits Ivanović (1981) with $p + 1$ such bases for $p$ prime. |

```json
{
 "standard": "cited-places v1",
 "places": [
  {
   "key": "klappenecker2003",
   "place": "Theorem 2",
   "opened": "https://arxiv.org/abs/quant-ph/0309120v1",
   "edition": "v1 of 15 September 2003",
   "words": "Theorem 2. Let Fq be a finite field with odd characteristic p. ... The standard basis and the sets Ba , with a ∈ Fq , form an extremal set of q + 1 mutually unbiased bases of Cq ."
  },
  {
   "key": "klappenecker2003",
   "place": "Example 1",
   "opened": "https://arxiv.org/abs/quant-ph/0309120v1",
   "edition": "v1 of 15 September 2003",
   "words": "Example 1. In dimension 3, this construction yields the bases ... which form together with the standard basis four mutually unbiased bases."
  }
 ]
}
```
