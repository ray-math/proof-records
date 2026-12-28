import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange379Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange379Table : List Erdos1011PriceWitness := [
  ⟨379, 1, 6, 6, 52⟩,
  ⟨379, 2, 6, 4, 52⟩,
  ⟨379, 8, 6, 4, 52⟩,
  ⟨379, 9, 6, 6, 84⟩,
  ⟨379, 10, 6, 6, 84⟩,
  ⟨379, 16, 6, 6, 52⟩,
  ⟨379, 18, 6, 6, 84⟩,
  ⟨379, 32, 6, 6, 52⟩,
  ⟨379, 33, 6, 8, 84⟩,
  ⟨379, 34, 6, 6, 84⟩,
  ⟨379, 40, 6, 6, 84⟩,
  ⟨379, 41, 6, 8, 106⟩,
  ⟨379, 42, 6, 8, 106⟩,
  ⟨379, 48, 6, 8, 84⟩,
  ⟨379, 50, 6, 8, 106⟩,
  ⟨379, 64, 6, 6, 52⟩,
  ⟨379, 65, 6, 8, 84⟩,
  ⟨379, 66, 6, 6, 84⟩,
  ⟨379, 72, 6, 6, 84⟩,
  ⟨379, 73, 6, 8, 106⟩,
  ⟨379, 74, 6, 8, 106⟩,
  ⟨379, 80, 6, 8, 84⟩,
  ⟨379, 82, 6, 8, 106⟩,
  ⟨379, 96, 6, 8, 84⟩,
  ⟨379, 97, 4, 10, 106⟩,
  ⟨379, 98, 6, 8, 106⟩,
  ⟨379, 104, 6, 8, 106⟩,
  ⟨379, 105, 4, 10, 116⟩,
  ⟨379, 106, 5, 10, 120⟩,
  ⟨379, 112, 4, 10, 106⟩,
  ⟨379, 114, 4, 10, 116⟩,
  ⟨379, 256, 6, 6, 52⟩,
  ⟨379, 257, 6, 8, 84⟩,
  ⟨379, 258, 6, 6, 84⟩,
  ⟨379, 264, 6, 6, 84⟩,
  ⟨379, 265, 6, 8, 106⟩,
  ⟨379, 266, 6, 8, 106⟩,
  ⟨379, 272, 6, 8, 84⟩,
  ⟨379, 274, 6, 8, 106⟩,
  ⟨379, 288, 6, 8, 84⟩,
  ⟨379, 289, 4, 10, 106⟩,
  ⟨379, 290, 6, 8, 106⟩,
  ⟨379, 296, 6, 8, 106⟩,
  ⟨379, 297, 4, 10, 116⟩,
  ⟨379, 298, 5, 10, 120⟩,
  ⟨379, 304, 4, 10, 106⟩,
  ⟨379, 306, 4, 10, 116⟩,
  ⟨379, 320, 6, 8, 84⟩,
  ⟨379, 321, 4, 10, 106⟩,
  ⟨379, 322, 6, 8, 106⟩,
  ⟨379, 328, 6, 8, 106⟩,
  ⟨379, 329, 4, 10, 116⟩,
  ⟨379, 330, 5, 10, 120⟩,
  ⟨379, 336, 4, 10, 106⟩,
  ⟨379, 338, 4, 10, 116⟩,
  ⟨379, 352, 4, 10, 104⟩,
  ⟨379, 353, 4, 12, 110⟩,
  ⟨379, 354, 4, 10, 114⟩,
  ⟨379, 360, 4, 10, 114⟩,
  ⟨379, 361, 4, 12, 112⟩,
  ⟨379, 362, 4, 12, 120⟩,
  ⟨379, 368, 4, 12, 110⟩,
  ⟨379, 370, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange379Keys : erdos1011PriceS10A6L5StarRange379Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange379Domain 379 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange379Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange379Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange379 {R J : Nat}
    (hR : 379 ≤ R ∧ R < 380) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange379Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange379Keys erdos1011PriceS10A6L5StarRange379Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange379
