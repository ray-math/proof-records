import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range492Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range492Table : List Erdos1011PriceWitness := [
  ⟨492, 4, 4, 4, 36⟩,
  ⟨492, 8, 6, 4, 34⟩,
  ⟨492, 32, 6, 4, 34⟩,
  ⟨492, 36, 4, 4, 54⟩,
  ⟨492, 40, 4, 4, 56⟩,
  ⟨492, 64, 4, 4, 36⟩,
  ⟨492, 68, 4, 6, 52⟩,
  ⟨492, 72, 4, 4, 54⟩,
  ⟨492, 128, 4, 6, 34⟩,
  ⟨492, 132, 4, 6, 52⟩,
  ⟨492, 136, 4, 6, 52⟩,
  ⟨492, 160, 4, 6, 52⟩,
  ⟨492, 164, 4, 6, 64⟩,
  ⟨492, 168, 4, 6, 66⟩,
  ⟨492, 192, 4, 6, 52⟩,
  ⟨492, 196, 3, 6, 64⟩,
  ⟨492, 200, 4, 6, 64⟩,
  ⟨492, 256, 4, 6, 34⟩,
  ⟨492, 260, 4, 6, 52⟩,
  ⟨492, 264, 4, 6, 52⟩,
  ⟨492, 288, 4, 6, 52⟩,
  ⟨492, 292, 4, 6, 64⟩,
  ⟨492, 296, 4, 6, 66⟩,
  ⟨492, 320, 4, 6, 52⟩,
  ⟨492, 324, 3, 6, 64⟩,
  ⟨492, 328, 4, 6, 64⟩,
  ⟨492, 384, 4, 6, 52⟩,
  ⟨492, 388, 3, 8, 60⟩,
  ⟨492, 392, 3, 8, 63⟩,
  ⟨492, 416, 3, 8, 63⟩,
  ⟨492, 420, 2, 8, 62⟩,
  ⟨492, 424, 2, 8, 66⟩,
  ⟨492, 448, 3, 8, 60⟩,
  ⟨492, 452, 2, 8, 60⟩,
  ⟨492, 456, 2, 8, 62⟩]

theorem erdos1011PriceS9A4L7Range492Keys : erdos1011PriceS9A4L7Range492Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range492Domain 492 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range492Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range492Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range492 {R J : Nat}
    (hR : 492 ≤ R ∧ R < 493) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range492Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range492Keys erdos1011PriceS9A4L7Range492Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range492
