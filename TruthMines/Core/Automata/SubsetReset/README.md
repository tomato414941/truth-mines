# Subset reset times and bounded fibers

Shared established infrastructure of the triple and four-state
rendezvous proofs, not a new rendezvous bound.

- [Basic](Basic.lean): minimum merging time of a subset, attainment,
  singleton time, merge edges, preimage time, and pair omission.
- [NoTriple](NoTriple.lean): general finite fiber caps, time
  monotonicity and restriction to the sink, no-triple
  specialization, doubled outputs and short merge exclusion.
- [Avoidance](Avoidance.lean): short avoidance of fast subsets
  under the no-triple hypothesis, using the existing Krylov
  short-word stabilization.
- [Sink](Sink.lean): the common absorption-and-sink-reset argument
  for any finite fiber cap, plus its positive fiber witness shared by SetRendezvous. The original sharp numerical sink
  estimates remain in both Results.

Existing specialized prices, cell covers, and quantitative
rendezvous proofs stay in their original packages.
