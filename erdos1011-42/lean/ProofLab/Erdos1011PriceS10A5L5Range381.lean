import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range381Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range381Table : List Erdos1011PriceWitness := [
  ⟨381, 1, 6, 4, 52⟩,
  ⟨381, 4, 6, 4, 52⟩,
  ⟨381, 5, 6, 6, 84⟩,
  ⟨381, 8, 6, 6, 52⟩,
  ⟨381, 9, 6, 6, 84⟩,
  ⟨381, 16, 6, 6, 52⟩,
  ⟨381, 20, 6, 6, 84⟩,
  ⟨381, 32, 6, 6, 52⟩,
  ⟨381, 33, 6, 6, 84⟩,
  ⟨381, 36, 6, 6, 84⟩,
  ⟨381, 37, 6, 8, 106⟩,
  ⟨381, 40, 6, 8, 84⟩,
  ⟨381, 41, 6, 8, 106⟩,
  ⟨381, 48, 6, 8, 84⟩,
  ⟨381, 52, 6, 8, 106⟩,
  ⟨381, 64, 6, 6, 52⟩,
  ⟨381, 65, 6, 6, 84⟩,
  ⟨381, 68, 6, 6, 84⟩,
  ⟨381, 69, 6, 8, 106⟩,
  ⟨381, 72, 6, 8, 84⟩,
  ⟨381, 73, 6, 8, 106⟩,
  ⟨381, 80, 6, 8, 84⟩,
  ⟨381, 84, 6, 8, 106⟩,
  ⟨381, 96, 6, 8, 84⟩,
  ⟨381, 97, 6, 8, 106⟩,
  ⟨381, 100, 6, 8, 106⟩,
  ⟨381, 101, 5, 10, 118⟩,
  ⟨381, 104, 4, 10, 104⟩,
  ⟨381, 105, 4, 10, 112⟩,
  ⟨381, 112, 4, 10, 104⟩,
  ⟨381, 116, 4, 10, 112⟩,
  ⟨381, 256, 6, 6, 52⟩,
  ⟨381, 257, 6, 6, 84⟩,
  ⟨381, 260, 6, 6, 84⟩,
  ⟨381, 261, 6, 8, 106⟩,
  ⟨381, 264, 6, 8, 84⟩,
  ⟨381, 265, 6, 8, 106⟩,
  ⟨381, 272, 6, 8, 84⟩,
  ⟨381, 276, 6, 8, 106⟩,
  ⟨381, 288, 6, 8, 84⟩,
  ⟨381, 289, 6, 8, 106⟩,
  ⟨381, 292, 6, 8, 106⟩,
  ⟨381, 293, 5, 10, 118⟩,
  ⟨381, 296, 4, 10, 104⟩,
  ⟨381, 297, 4, 10, 112⟩,
  ⟨381, 304, 4, 10, 104⟩,
  ⟨381, 308, 4, 10, 112⟩,
  ⟨381, 320, 6, 8, 84⟩,
  ⟨381, 321, 6, 8, 106⟩,
  ⟨381, 324, 6, 8, 106⟩,
  ⟨381, 325, 5, 10, 118⟩,
  ⟨381, 328, 4, 10, 104⟩,
  ⟨381, 329, 4, 10, 112⟩,
  ⟨381, 336, 4, 10, 104⟩,
  ⟨381, 340, 4, 10, 112⟩,
  ⟨381, 352, 4, 10, 102⟩,
  ⟨381, 353, 4, 10, 110⟩,
  ⟨381, 356, 4, 10, 110⟩,
  ⟨381, 357, 4, 10, 110⟩,
  ⟨381, 360, 4, 10, 102⟩,
  ⟨381, 361, 4, 10, 102⟩,
  ⟨381, 368, 4, 10, 102⟩,
  ⟨381, 372, 4, 10, 102⟩]

theorem erdos1011PriceS10A5L5Range381Keys : erdos1011PriceS10A5L5Range381Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range381Domain 381 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range381Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range381Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range381 {R J : Nat}
    (hR : 381 ≤ R ∧ R < 382) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range381Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range381Keys erdos1011PriceS10A5L5Range381Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range381
