import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange433Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange433Table : List Erdos1011PriceWitness := [
  ⟨433, 1, 8, 8, 46⟩,
  ⟨433, 16, 8, 8, 46⟩,
  ⟨433, 32, 8, 8, 46⟩,
  ⟨433, 33, 8, 10, 72⟩,
  ⟨433, 48, 8, 10, 72⟩,
  ⟨433, 128, 8, 8, 46⟩,
  ⟨433, 129, 8, 10, 72⟩,
  ⟨433, 144, 8, 10, 72⟩,
  ⟨433, 160, 8, 10, 72⟩,
  ⟨433, 161, 8, 10, 86⟩,
  ⟨433, 176, 8, 10, 86⟩,
  ⟨433, 256, 8, 8, 46⟩,
  ⟨433, 257, 8, 10, 72⟩,
  ⟨433, 272, 8, 10, 72⟩,
  ⟨433, 288, 8, 10, 72⟩,
  ⟨433, 289, 8, 10, 86⟩,
  ⟨433, 304, 8, 10, 86⟩,
  ⟨433, 384, 8, 10, 72⟩,
  ⟨433, 385, 8, 10, 86⟩,
  ⟨433, 400, 8, 10, 86⟩,
  ⟨433, 416, 6, 12, 82⟩,
  ⟨433, 417, 6, 12, 82⟩,
  ⟨433, 432, 6, 12, 82⟩,
  ⟨434, 2, 10, 6, 48⟩,
  ⟨434, 16, 10, 6, 48⟩,
  ⟨434, 18, 8, 8, 76⟩,
  ⟨434, 32, 8, 10, 50⟩,
  ⟨434, 34, 8, 10, 76⟩,
  ⟨434, 48, 8, 10, 76⟩,
  ⟨434, 50, 8, 10, 86⟩,
  ⟨434, 128, 8, 10, 50⟩,
  ⟨434, 130, 8, 10, 76⟩,
  ⟨434, 144, 8, 10, 76⟩,
  ⟨434, 146, 8, 10, 86⟩,
  ⟨434, 160, 8, 10, 76⟩,
  ⟨434, 162, 8, 10, 88⟩,
  ⟨434, 176, 8, 10, 88⟩,
  ⟨434, 178, 8, 12, 84⟩,
  ⟨434, 256, 8, 10, 50⟩,
  ⟨434, 258, 8, 10, 76⟩,
  ⟨434, 272, 8, 10, 76⟩,
  ⟨434, 274, 8, 10, 86⟩,
  ⟨434, 288, 8, 10, 76⟩,
  ⟨434, 290, 8, 10, 88⟩,
  ⟨434, 304, 8, 10, 88⟩,
  ⟨434, 306, 8, 12, 84⟩,
  ⟨434, 384, 8, 10, 76⟩,
  ⟨434, 386, 8, 10, 88⟩,
  ⟨434, 400, 8, 10, 88⟩,
  ⟨434, 402, 8, 12, 84⟩,
  ⟨434, 416, 6, 12, 80⟩,
  ⟨434, 418, 4, 12, 80⟩,
  ⟨434, 432, 4, 12, 80⟩,
  ⟨434, 434, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange433Keys : erdos1011PriceS10A7L5EdgeRange433Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange433Domain 433 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange433Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange433Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange433 {R J : Nat}
    (hR : 433 ≤ R ∧ R < 435) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange433Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange433Keys erdos1011PriceS10A7L5EdgeRange433Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange433
