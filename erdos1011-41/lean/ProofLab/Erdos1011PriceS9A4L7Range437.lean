import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range437Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range437Table : List Erdos1011PriceWitness := [
  ⟨437, 1, 6, 2, 38⟩,
  ⟨437, 4, 6, 2, 38⟩,
  ⟨437, 5, 6, 4, 60⟩,
  ⟨437, 16, 6, 4, 40⟩,
  ⟨437, 17, 6, 4, 62⟩,
  ⟨437, 20, 6, 4, 64⟩,
  ⟨437, 21, 4, 4, 76⟩,
  ⟨437, 32, 6, 4, 40⟩,
  ⟨437, 33, 6, 4, 64⟩,
  ⟨437, 36, 6, 4, 62⟩,
  ⟨437, 37, 4, 4, 76⟩,
  ⟨437, 128, 6, 6, 40⟩,
  ⟨437, 129, 4, 6, 60⟩,
  ⟨437, 132, 4, 6, 60⟩,
  ⟨437, 133, 4, 6, 70⟩,
  ⟨437, 144, 4, 6, 60⟩,
  ⟨437, 145, 4, 6, 70⟩,
  ⟨437, 148, 4, 6, 72⟩,
  ⟨437, 149, 4, 6, 76⟩,
  ⟨437, 160, 4, 6, 60⟩,
  ⟨437, 161, 4, 6, 72⟩,
  ⟨437, 164, 4, 6, 70⟩,
  ⟨437, 165, 4, 6, 76⟩,
  ⟨437, 256, 6, 6, 40⟩,
  ⟨437, 257, 4, 6, 60⟩,
  ⟨437, 260, 4, 6, 60⟩,
  ⟨437, 261, 4, 6, 70⟩,
  ⟨437, 272, 4, 6, 60⟩,
  ⟨437, 273, 4, 6, 70⟩,
  ⟨437, 276, 4, 6, 72⟩,
  ⟨437, 277, 4, 6, 76⟩,
  ⟨437, 288, 4, 6, 60⟩,
  ⟨437, 289, 4, 6, 72⟩,
  ⟨437, 292, 4, 6, 70⟩,
  ⟨437, 293, 4, 6, 76⟩,
  ⟨437, 384, 3, 8, 52⟩,
  ⟨437, 385, 2, 8, 62⟩,
  ⟨437, 388, 2, 8, 62⟩,
  ⟨437, 389, 0, 8, 64⟩,
  ⟨437, 400, 2, 8, 56⟩,
  ⟨437, 401, 0, 8, 58⟩,
  ⟨437, 404, 2, 8, 60⟩,
  ⟨437, 416, 2, 8, 56⟩,
  ⟨437, 417, 2, 8, 60⟩,
  ⟨437, 420, 0, 8, 58⟩,
  ⟨438, 2, 4, 4, 36⟩,
  ⟨438, 4, 6, 4, 34⟩,
  ⟨438, 16, 6, 4, 34⟩,
  ⟨438, 18, 4, 4, 54⟩,
  ⟨438, 20, 4, 4, 56⟩,
  ⟨438, 32, 4, 4, 36⟩,
  ⟨438, 34, 4, 6, 52⟩,
  ⟨438, 36, 4, 4, 54⟩,
  ⟨438, 128, 4, 6, 34⟩,
  ⟨438, 130, 4, 6, 52⟩,
  ⟨438, 132, 4, 6, 52⟩,
  ⟨438, 144, 4, 6, 52⟩,
  ⟨438, 146, 4, 6, 64⟩,
  ⟨438, 148, 4, 6, 66⟩,
  ⟨438, 160, 4, 6, 52⟩,
  ⟨438, 162, 3, 6, 64⟩,
  ⟨438, 164, 4, 6, 64⟩,
  ⟨438, 256, 4, 6, 34⟩,
  ⟨438, 258, 4, 6, 52⟩,
  ⟨438, 260, 4, 6, 52⟩,
  ⟨438, 272, 4, 6, 52⟩,
  ⟨438, 274, 4, 6, 64⟩,
  ⟨438, 276, 4, 6, 66⟩,
  ⟨438, 288, 4, 6, 52⟩,
  ⟨438, 290, 3, 6, 64⟩,
  ⟨438, 292, 4, 6, 64⟩,
  ⟨438, 384, 4, 6, 52⟩,
  ⟨438, 386, 3, 8, 60⟩,
  ⟨438, 388, 3, 8, 63⟩,
  ⟨438, 400, 3, 8, 63⟩,
  ⟨438, 402, 2, 8, 62⟩,
  ⟨438, 404, 2, 8, 66⟩,
  ⟨438, 416, 3, 8, 60⟩,
  ⟨438, 418, 2, 8, 60⟩,
  ⟨438, 420, 2, 8, 62⟩]

theorem erdos1011PriceS9A4L7Range437Keys : erdos1011PriceS9A4L7Range437Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range437Domain 437 2 := by decide +kernel

theorem erdos1011PriceS9A4L7Range437Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range437Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range437 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 439) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range437Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range437Keys erdos1011PriceS9A4L7Range437Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range437
