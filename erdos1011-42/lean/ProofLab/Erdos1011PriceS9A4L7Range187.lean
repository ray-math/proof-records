import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range187Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range187Table : List Erdos1011PriceWitness := [
  ⟨187, 1, 6, 4, 40⟩,
  ⟨187, 2, 6, 4, 40⟩,
  ⟨187, 8, 6, 4, 40⟩,
  ⟨187, 9, 6, 6, 64⟩,
  ⟨187, 10, 6, 6, 66⟩,
  ⟨187, 16, 6, 6, 40⟩,
  ⟨187, 17, 4, 6, 64⟩,
  ⟨187, 18, 4, 6, 64⟩,
  ⟨187, 32, 6, 4, 40⟩,
  ⟨187, 33, 6, 6, 66⟩,
  ⟨187, 34, 6, 6, 64⟩,
  ⟨187, 40, 6, 6, 64⟩,
  ⟨187, 41, 4, 6, 80⟩,
  ⟨187, 42, 4, 6, 80⟩,
  ⟨187, 128, 6, 6, 40⟩,
  ⟨187, 129, 4, 6, 64⟩,
  ⟨187, 130, 4, 6, 64⟩,
  ⟨187, 136, 4, 6, 64⟩,
  ⟨187, 137, 4, 8, 74⟩,
  ⟨187, 138, 4, 8, 74⟩,
  ⟨187, 144, 4, 8, 56⟩,
  ⟨187, 145, 4, 8, 66⟩,
  ⟨187, 146, 4, 8, 66⟩,
  ⟨187, 160, 4, 6, 64⟩,
  ⟨187, 161, 4, 8, 74⟩,
  ⟨187, 162, 4, 8, 74⟩,
  ⟨187, 168, 4, 8, 74⟩,
  ⟨187, 169, 4, 8, 76⟩,
  ⟨187, 170, 4, 8, 76⟩,
  ⟨188, 4, 6, 6, 36⟩,
  ⟨188, 8, 6, 6, 36⟩,
  ⟨188, 16, 6, 6, 36⟩,
  ⟨188, 20, 6, 8, 56⟩,
  ⟨188, 32, 6, 6, 36⟩,
  ⟨188, 36, 6, 6, 56⟩,
  ⟨188, 40, 6, 8, 56⟩,
  ⟨188, 128, 6, 6, 36⟩,
  ⟨188, 132, 6, 8, 56⟩,
  ⟨188, 136, 6, 8, 54⟩,
  ⟨188, 144, 6, 8, 54⟩,
  ⟨188, 148, 6, 8, 62⟩,
  ⟨188, 160, 6, 8, 56⟩,
  ⟨188, 164, 6, 8, 64⟩,
  ⟨188, 168, 6, 8, 62⟩,
  ⟨189, 1, 6, 2, 40⟩,
  ⟨189, 4, 6, 4, 42⟩,
  ⟨189, 5, 6, 4, 66⟩,
  ⟨189, 8, 6, 6, 42⟩,
  ⟨189, 9, 6, 6, 66⟩,
  ⟨189, 16, 6, 6, 42⟩,
  ⟨189, 17, 6, 6, 66⟩,
  ⟨189, 20, 6, 6, 68⟩,
  ⟨189, 21, 4, 6, 82⟩,
  ⟨189, 32, 6, 4, 42⟩,
  ⟨189, 33, 6, 4, 66⟩,
  ⟨189, 36, 6, 6, 66⟩,
  ⟨189, 37, 6, 6, 80⟩,
  ⟨189, 40, 6, 6, 68⟩,
  ⟨189, 41, 4, 6, 82⟩,
  ⟨189, 128, 6, 6, 42⟩,
  ⟨189, 129, 6, 6, 66⟩,
  ⟨189, 132, 6, 6, 68⟩,
  ⟨189, 133, 4, 6, 82⟩,
  ⟨189, 136, 4, 8, 62⟩,
  ⟨189, 137, 4, 8, 74⟩,
  ⟨189, 144, 4, 8, 62⟩,
  ⟨189, 145, 4, 8, 74⟩,
  ⟨189, 148, 4, 8, 72⟩,
  ⟨189, 149, 4, 8, 76⟩,
  ⟨189, 160, 6, 6, 68⟩,
  ⟨189, 161, 4, 6, 82⟩,
  ⟨189, 164, 4, 8, 80⟩,
  ⟨189, 165, 4, 8, 84⟩,
  ⟨189, 168, 4, 8, 72⟩,
  ⟨189, 169, 4, 8, 76⟩]

theorem erdos1011PriceS9A4L7Range187Keys : erdos1011PriceS9A4L7Range187Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range187Domain 187 3 := by decide +kernel

theorem erdos1011PriceS9A4L7Range187Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range187Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range187 {R J : Nat}
    (hR : 187 ≤ R ∧ R < 190) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range187Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range187Keys erdos1011PriceS9A4L7Range187Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range187
