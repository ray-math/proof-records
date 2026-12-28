import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range435Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range435Table : List Erdos1011PriceWitness := [
  ⟨435, 1, 6, 4, 34⟩,
  ⟨435, 2, 4, 4, 36⟩,
  ⟨435, 16, 4, 4, 36⟩,
  ⟨435, 17, 4, 4, 54⟩,
  ⟨435, 18, 4, 6, 52⟩,
  ⟨435, 32, 6, 4, 34⟩,
  ⟨435, 33, 4, 4, 56⟩,
  ⟨435, 34, 4, 4, 54⟩,
  ⟨435, 128, 4, 6, 34⟩,
  ⟨435, 129, 4, 6, 52⟩,
  ⟨435, 130, 4, 6, 52⟩,
  ⟨435, 144, 4, 6, 52⟩,
  ⟨435, 145, 4, 6, 64⟩,
  ⟨435, 146, 3, 6, 64⟩,
  ⟨435, 160, 4, 6, 52⟩,
  ⟨435, 161, 4, 6, 66⟩,
  ⟨435, 162, 4, 6, 64⟩,
  ⟨435, 256, 4, 6, 34⟩,
  ⟨435, 257, 4, 6, 52⟩,
  ⟨435, 258, 4, 6, 52⟩,
  ⟨435, 272, 4, 6, 52⟩,
  ⟨435, 273, 4, 6, 64⟩,
  ⟨435, 274, 3, 6, 64⟩,
  ⟨435, 288, 4, 6, 52⟩,
  ⟨435, 289, 4, 6, 66⟩,
  ⟨435, 290, 4, 6, 64⟩,
  ⟨435, 384, 4, 6, 52⟩,
  ⟨435, 385, 3, 8, 63⟩,
  ⟨435, 386, 3, 8, 60⟩,
  ⟨435, 400, 3, 8, 60⟩,
  ⟨435, 401, 2, 8, 62⟩,
  ⟨435, 402, 2, 8, 60⟩,
  ⟨435, 416, 3, 8, 63⟩,
  ⟨435, 417, 2, 8, 66⟩,
  ⟨435, 418, 2, 8, 62⟩,
  ⟨436, 4, 6, 4, 32⟩,
  ⟨436, 16, 6, 4, 34⟩,
  ⟨436, 20, 6, 6, 52⟩,
  ⟨436, 32, 6, 6, 34⟩,
  ⟨436, 36, 6, 6, 52⟩,
  ⟨436, 128, 6, 6, 34⟩,
  ⟨436, 132, 6, 6, 52⟩,
  ⟨436, 144, 6, 6, 54⟩,
  ⟨436, 148, 6, 8, 62⟩,
  ⟨436, 160, 4, 8, 54⟩,
  ⟨436, 164, 4, 8, 62⟩,
  ⟨436, 256, 6, 6, 34⟩,
  ⟨436, 260, 6, 6, 52⟩,
  ⟨436, 272, 6, 6, 54⟩,
  ⟨436, 276, 6, 8, 62⟩,
  ⟨436, 288, 4, 8, 54⟩,
  ⟨436, 292, 4, 8, 62⟩,
  ⟨436, 384, 4, 8, 46⟩,
  ⟨436, 388, 4, 8, 54⟩,
  ⟨436, 400, 4, 8, 52⟩,
  ⟨436, 404, 4, 8, 52⟩,
  ⟨436, 416, 3, 8, 50⟩,
  ⟨436, 420, 2, 8, 50⟩]

theorem erdos1011PriceS9A4L7Range435Keys : erdos1011PriceS9A4L7Range435Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range435Domain 435 2 := by decide +kernel

theorem erdos1011PriceS9A4L7Range435Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range435Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range435 {R J : Nat}
    (hR : 435 ≤ R ∧ R < 437) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range435Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range435Keys erdos1011PriceS9A4L7Range435Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range435
