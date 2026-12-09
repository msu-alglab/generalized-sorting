
\# Generalized Sorting in an optimal expected number of queries

Given is an undirected graph G \= (V,E) and a hidden total order on E with an underlying directed hamiltonian path. By querying an edge, one can reveal the hidden direction of an edge. The goal in the Generalized Sorting problem is to find this hamiltonian path using as few edge queries as possible. In the case where G is the complete graph, the problem is equivalent to the usual sorting problem.

This paper shows a polynomial-time algorithm using an optimal number of O(n log(m / n)) many queries.

\#\# AI Disclosure

This work is LLM generated. The authors stated in the paper have used GPT Astra and Claude in producing the results, the writeup, and the Lean formalization.

\#\# Intention of publication

The authors stated in the paper, together with potential authors of previous results, are working on an exposure of the results. The intention is to understand, possibly simplify the results and produce a paper for publication.

\#\# Lean formalization

In addition to the paper, we provide an LLM generated Lean formalization of the query complexity for an earlier version of the paper. See \[lean\]. So far the query complexity bound is established but the running time is not.

[Repo link](https://github.com/msu-alglab/generalized-sorting)
[Paper link](https://github.com/msu-alglab/generalized-sorting/blob/main/generalized_sorting.pdf)
