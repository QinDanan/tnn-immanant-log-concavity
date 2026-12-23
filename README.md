# Real-Rootedness of Mixed Principal-Minor Polynomials and Immanant Log-Concavity for Totally Nonnegative Matrices

A two-matrix real-rootedness theorem for totally nonnegative matrices yields normalized induced sign-character immanant log-concavity.

**Manuscript** [Read the paper (PDF)](paper/paper.pdf)  
**Status** Public preprint · **Version** 1.0.1 · 2026-12-23

## Problem and prior work

J. Borcea and P. Brändén, *Applications of stable polynomials to mixed determinants: Johnson's conjectures, unimodality, and symmetrized Fischer products*, Duke Mathematical Journal 143 (2008), 205–223, studied mixed determinants and immanant inequalities. The manuscript addresses the totally nonnegative analogue of the normalized induced sign-character immanant log-concavity inequality.

## Main result

For every pair of totally nonnegative matrices A and B of the same order, the mixed principal-minor polynomial

$$\eta(tA,B)=\sum_{I\subseteq[n]}\det(A_I)\det(B_{I^c})t^{|I|}$$

either vanishes identically or has only real nonpositive roots. For strictly totally positive A and B, its roots are distinct and strictly negative.

- Setting B = A and applying Newton's inequalities gives the normalized immanant log-concavity inequality for every internal index.
- Explicit witnesses show that the relevant coefficientwise nonnegative expansion can fail at order four and that the multivariate determinant need not be Lorentzian or real stable at order three.
- The proof uses planar-network matching, Jacobi complementary minors, Walsh–Hadamard Parseval positivity, and Schur-complement interlacing.

**Scope** The log-concavity result concerns the specified normalized induced sign-character immanants. The theorem is analytical; finite computational checks supplement the proof.

## Reproduce

Python 3.9+ and SymPy are required.

```bash
python3 -m pip install -r code/requirements.txt
python3 code/verify.py --write-certificate artifacts/reproduced_certificate.json
```

The script performs five groups of exact rational, symbolic, and Sturm checks. The archived [certificate](artifacts/borcea_branden_tnn_certificate.json) and [verification log](artifacts/verification_log.txt) record the deposited version's results.

## Records and versions

- [Zenodo preprint, DOI: 10.5281/zenodo.25550394](https://doi.org/10.5281/zenodo.25550394) · Preferred paper record. The repository PDF matches the deposited file.

## Citation

See [CITATION.cff](CITATION.cff) for citation metadata.

## License

See [LICENSES.md](LICENSES.md) for the manuscript, verification code, and certificate licenses.
