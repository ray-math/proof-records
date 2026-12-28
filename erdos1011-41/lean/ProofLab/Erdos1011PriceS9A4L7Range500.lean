import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range500Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range500Table : List Erdos1011PriceWitness := [
  ⟨500, 4, 6, 2, 34⟩,
  ⟨500, 16, 6, 4, 34⟩,
  ⟨500, 20, 4, 4, 56⟩,
  ⟨500, 32, 4, 6, 36⟩,
  ⟨500, 36, 4, 6, 54⟩,
  ⟨500, 64, 6, 4, 36⟩,
  ⟨500, 68, 4, 4, 54⟩,
  ⟨500, 80, 4, 4, 56⟩,
  ⟨500, 84, 4, 6, 66⟩,
  ⟨500, 128, 4, 6, 36⟩,
  ⟨500, 132, 4, 6, 54⟩,
  ⟨500, 144, 4, 6, 54⟩,
  ⟨500, 148, 4, 6, 66⟩,
  ⟨500, 160, 4, 6, 54⟩,
  ⟨500, 164, 4, 6, 66⟩,
  ⟨500, 192, 4, 6, 54⟩,
  ⟨500, 196, 4, 6, 64⟩,
  ⟨500, 208, 4, 6, 66⟩,
  ⟨500, 212, 4, 6, 72⟩,
  ⟨500, 256, 4, 6, 36⟩,
  ⟨500, 260, 4, 6, 54⟩,
  ⟨500, 272, 4, 6, 54⟩,
  ⟨500, 276, 4, 6, 66⟩,
  ⟨500, 288, 4, 6, 54⟩,
  ⟨500, 292, 4, 6, 66⟩,
  ⟨500, 320, 4, 6, 54⟩,
  ⟨500, 324, 4, 6, 64⟩,
  ⟨500, 336, 4, 6, 66⟩,
  ⟨500, 340, 4, 6, 72⟩,
  ⟨500, 384, 4, 6, 54⟩,
  ⟨500, 388, 4, 6, 66⟩,
  ⟨500, 400, 3, 8, 66⟩,
  ⟨500, 404, 2, 8, 70⟩,
  ⟨500, 416, 3, 8, 59⟩,
  ⟨500, 420, 2, 8, 62⟩,
  ⟨500, 448, 3, 8, 63⟩,
  ⟨500, 452, 2, 8, 66⟩,
  ⟨500, 464, 2, 8, 66⟩]

theorem erdos1011PriceS9A4L7Range500Keys : erdos1011PriceS9A4L7Range500Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range500Domain 500 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range500Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range500Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range500 {R J : Nat}
    (hR : 500 ≤ R ∧ R < 501) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range500Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range500Keys erdos1011PriceS9A4L7Range500Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range500
