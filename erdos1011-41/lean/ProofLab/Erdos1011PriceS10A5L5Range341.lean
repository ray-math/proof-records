import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range341Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range341Table : List Erdos1011PriceWitness := [
  ⟨341, 1, 10, 8, 50⟩,
  ⟨341, 4, 10, 6, 48⟩,
  ⟨341, 5, 10, 8, 80⟩,
  ⟨341, 16, 10, 8, 50⟩,
  ⟨341, 20, 10, 8, 80⟩,
  ⟨341, 64, 10, 10, 50⟩,
  ⟨341, 65, 8, 10, 80⟩,
  ⟨341, 68, 10, 10, 80⟩,
  ⟨341, 69, 8, 10, 90⟩,
  ⟨341, 80, 8, 10, 80⟩,
  ⟨341, 84, 8, 10, 90⟩,
  ⟨341, 256, 10, 10, 50⟩,
  ⟨341, 257, 8, 10, 80⟩,
  ⟨341, 260, 10, 10, 80⟩,
  ⟨341, 261, 8, 10, 90⟩,
  ⟨341, 272, 8, 10, 80⟩,
  ⟨341, 276, 8, 10, 90⟩,
  ⟨341, 320, 8, 10, 72⟩,
  ⟨341, 321, 6, 10, 80⟩,
  ⟨341, 324, 8, 10, 82⟩,
  ⟨341, 325, 8, 10, 74⟩,
  ⟨341, 336, 6, 10, 80⟩,
  ⟨341, 340, 8, 10, 74⟩,
  ⟨342, 2, 10, 8, 50⟩,
  ⟨342, 4, 10, 8, 50⟩,
  ⟨342, 16, 10, 6, 48⟩,
  ⟨342, 18, 10, 8, 80⟩,
  ⟨342, 20, 10, 8, 80⟩,
  ⟨342, 64, 10, 10, 50⟩,
  ⟨342, 66, 8, 10, 80⟩,
  ⟨342, 68, 8, 10, 80⟩,
  ⟨342, 80, 10, 10, 80⟩,
  ⟨342, 82, 8, 10, 90⟩,
  ⟨342, 84, 8, 10, 90⟩,
  ⟨342, 256, 10, 10, 50⟩,
  ⟨342, 258, 8, 10, 80⟩,
  ⟨342, 260, 8, 10, 80⟩,
  ⟨342, 272, 10, 10, 80⟩,
  ⟨342, 274, 8, 10, 90⟩,
  ⟨342, 276, 8, 10, 90⟩,
  ⟨342, 320, 8, 10, 72⟩,
  ⟨342, 322, 6, 10, 80⟩,
  ⟨342, 324, 6, 10, 80⟩,
  ⟨342, 336, 8, 10, 82⟩,
  ⟨342, 338, 8, 10, 74⟩,
  ⟨342, 340, 8, 10, 74⟩,
  ⟨343, 1, 8, 8, 56⟩,
  ⟨343, 2, 8, 8, 56⟩,
  ⟨343, 4, 8, 6, 56⟩,
  ⟨343, 5, 8, 8, 90⟩,
  ⟨343, 16, 8, 6, 56⟩,
  ⟨343, 18, 8, 8, 90⟩,
  ⟨343, 20, 8, 8, 90⟩,
  ⟨343, 64, 8, 8, 56⟩,
  ⟨343, 65, 8, 10, 88⟩,
  ⟨343, 66, 8, 10, 88⟩,
  ⟨343, 68, 8, 8, 90⟩,
  ⟨343, 69, 8, 10, 106⟩,
  ⟨343, 80, 8, 8, 90⟩,
  ⟨343, 82, 8, 10, 106⟩,
  ⟨343, 84, 8, 10, 108⟩,
  ⟨343, 256, 8, 8, 56⟩,
  ⟨343, 257, 8, 10, 88⟩,
  ⟨343, 258, 8, 10, 88⟩,
  ⟨343, 260, 8, 8, 90⟩,
  ⟨343, 261, 8, 10, 106⟩,
  ⟨343, 272, 8, 8, 90⟩,
  ⟨343, 274, 8, 10, 106⟩,
  ⟨343, 276, 8, 10, 108⟩,
  ⟨343, 320, 8, 10, 88⟩,
  ⟨343, 321, 6, 10, 100⟩,
  ⟨343, 322, 6, 10, 100⟩,
  ⟨343, 324, 8, 10, 106⟩,
  ⟨343, 325, 6, 10, 102⟩,
  ⟨343, 336, 8, 10, 106⟩,
  ⟨343, 338, 6, 10, 102⟩,
  ⟨343, 340, 8, 10, 108⟩]

theorem erdos1011PriceS10A5L5Range341Keys : erdos1011PriceS10A5L5Range341Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range341Domain 341 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range341Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range341Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range341 {R J : Nat}
    (hR : 341 ≤ R ∧ R < 344) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range341Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range341Keys erdos1011PriceS10A5L5Range341Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range341
