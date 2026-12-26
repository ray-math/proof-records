import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range492Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range492Table : List Erdos1011PriceWitness := [
  ⟨492, 4, 4, 4, 32⟩,
  ⟨492, 8, 4, 4, 32⟩,
  ⟨492, 32, 4, 4, 32⟩,
  ⟨492, 36, 4, 6, 50⟩,
  ⟨492, 40, 4, 6, 50⟩,
  ⟨492, 64, 4, 4, 32⟩,
  ⟨492, 68, 4, 6, 50⟩,
  ⟨492, 72, 4, 6, 50⟩,
  ⟨492, 96, 4, 6, 50⟩,
  ⟨492, 100, 4, 6, 64⟩,
  ⟨492, 104, 4, 6, 64⟩,
  ⟨492, 128, 4, 4, 32⟩,
  ⟨492, 132, 4, 6, 50⟩,
  ⟨492, 136, 4, 6, 50⟩,
  ⟨492, 160, 4, 6, 50⟩,
  ⟨492, 164, 4, 6, 64⟩,
  ⟨492, 168, 4, 6, 64⟩,
  ⟨492, 192, 4, 6, 50⟩,
  ⟨492, 196, 4, 6, 64⟩,
  ⟨492, 200, 4, 6, 64⟩,
  ⟨492, 224, 3, 8, 63⟩,
  ⟨492, 228, 3, 8, 70⟩,
  ⟨492, 232, 3, 8, 70⟩,
  ⟨492, 256, 4, 4, 32⟩,
  ⟨492, 260, 4, 6, 50⟩,
  ⟨492, 264, 4, 6, 50⟩,
  ⟨492, 288, 4, 6, 50⟩,
  ⟨492, 292, 4, 6, 64⟩,
  ⟨492, 296, 4, 6, 64⟩,
  ⟨492, 320, 4, 6, 50⟩,
  ⟨492, 324, 4, 6, 64⟩,
  ⟨492, 328, 4, 6, 64⟩,
  ⟨492, 352, 3, 8, 63⟩,
  ⟨492, 356, 3, 8, 70⟩,
  ⟨492, 360, 3, 8, 70⟩,
  ⟨492, 384, 4, 6, 50⟩,
  ⟨492, 388, 4, 6, 64⟩,
  ⟨492, 392, 4, 6, 64⟩,
  ⟨492, 416, 3, 8, 63⟩,
  ⟨492, 420, 3, 8, 70⟩,
  ⟨492, 424, 3, 8, 70⟩,
  ⟨492, 448, 3, 8, 63⟩,
  ⟨492, 452, 3, 8, 70⟩,
  ⟨492, 456, 3, 8, 70⟩,
  ⟨492, 480, 0, 10, 60⟩,
  ⟨492, 484, 0, 10, 60⟩,
  ⟨492, 488, 0, 10, 60⟩]

theorem erdos1011PriceS9A5L5Range492Keys : erdos1011PriceS9A5L5Range492Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range492Domain 492 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range492Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range492Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range492 {R J : Nat}
    (hR : 492 ≤ R ∧ R < 493) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range492Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range492Keys erdos1011PriceS9A5L5Range492Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range492
