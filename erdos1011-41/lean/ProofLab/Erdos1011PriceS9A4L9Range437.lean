import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range437Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range437Table : List Erdos1011PriceWitness := [
  ⟨437, 1, 6, 4, 38⟩,
  ⟨437, 4, 6, 2, 36⟩,
  ⟨437, 5, 4, 4, 60⟩,
  ⟨437, 16, 6, 4, 38⟩,
  ⟨437, 17, 4, 6, 58⟩,
  ⟨437, 20, 4, 4, 60⟩,
  ⟨437, 21, 4, 6, 70⟩,
  ⟨437, 32, 6, 4, 38⟩,
  ⟨437, 33, 4, 6, 58⟩,
  ⟨437, 36, 4, 4, 58⟩,
  ⟨437, 37, 4, 6, 68⟩,
  ⟨437, 128, 6, 4, 38⟩,
  ⟨437, 129, 4, 6, 58⟩,
  ⟨437, 132, 4, 4, 58⟩,
  ⟨437, 133, 4, 6, 68⟩,
  ⟨437, 144, 4, 6, 58⟩,
  ⟨437, 145, 4, 6, 66⟩,
  ⟨437, 148, 4, 6, 68⟩,
  ⟨437, 149, 4, 6, 72⟩,
  ⟨437, 160, 4, 6, 60⟩,
  ⟨437, 161, 4, 6, 70⟩,
  ⟨437, 164, 4, 6, 70⟩,
  ⟨437, 165, 4, 6, 74⟩,
  ⟨437, 256, 4, 6, 36⟩,
  ⟨437, 260, 4, 6, 54⟩,
  ⟨437, 272, 4, 6, 54⟩,
  ⟨437, 276, 4, 6, 66⟩,
  ⟨437, 288, 4, 6, 54⟩,
  ⟨437, 292, 3, 6, 64⟩,
  ⟨438, 2, 4, 4, 36⟩,
  ⟨438, 4, 4, 4, 36⟩,
  ⟨438, 16, 4, 4, 36⟩,
  ⟨438, 18, 4, 6, 52⟩,
  ⟨438, 20, 4, 6, 54⟩,
  ⟨438, 32, 4, 4, 36⟩,
  ⟨438, 34, 4, 6, 52⟩,
  ⟨438, 36, 4, 6, 52⟩,
  ⟨438, 128, 4, 4, 36⟩,
  ⟨438, 130, 4, 6, 52⟩,
  ⟨438, 132, 4, 6, 52⟩,
  ⟨438, 144, 4, 6, 52⟩,
  ⟨438, 146, 3, 6, 60⟩,
  ⟨438, 148, 4, 6, 64⟩,
  ⟨438, 160, 4, 6, 54⟩,
  ⟨438, 162, 4, 6, 64⟩,
  ⟨438, 164, 4, 6, 64⟩,
  ⟨438, 256, 4, 4, 36⟩,
  ⟨438, 258, 4, 6, 54⟩,
  ⟨438, 260, 4, 6, 52⟩,
  ⟨438, 272, 4, 6, 52⟩,
  ⟨438, 274, 4, 6, 64⟩,
  ⟨438, 276, 4, 6, 64⟩,
  ⟨438, 288, 4, 6, 52⟩,
  ⟨438, 290, 4, 6, 64⟩,
  ⟨438, 292, 3, 6, 60⟩]

theorem erdos1011PriceS9A4L9Range437Keys : erdos1011PriceS9A4L9Range437Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range437Domain 437 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range437Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range437Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range437 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 439) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range437Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range437Keys erdos1011PriceS9A4L9Range437Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range437
