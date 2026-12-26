import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range179Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range179Table : List Erdos1011PriceWitness := [
  ⟨179, 1, 6, 6, 38⟩,
  ⟨179, 2, 6, 6, 38⟩,
  ⟨179, 16, 6, 6, 38⟩,
  ⟨179, 17, 6, 6, 58⟩,
  ⟨179, 18, 6, 8, 56⟩,
  ⟨179, 32, 6, 6, 38⟩,
  ⟨179, 33, 6, 6, 60⟩,
  ⟨179, 34, 6, 6, 58⟩,
  ⟨179, 128, 6, 8, 36⟩,
  ⟨179, 129, 6, 8, 56⟩,
  ⟨179, 130, 6, 8, 56⟩,
  ⟨179, 144, 6, 8, 56⟩,
  ⟨179, 145, 4, 8, 66⟩,
  ⟨179, 146, 4, 8, 62⟩,
  ⟨179, 160, 6, 8, 56⟩,
  ⟨179, 161, 6, 8, 68⟩,
  ⟨179, 162, 4, 8, 66⟩,
  ⟨180, 4, 8, 6, 32⟩,
  ⟨180, 16, 8, 6, 34⟩,
  ⟨180, 20, 8, 8, 50⟩,
  ⟨180, 32, 8, 8, 34⟩,
  ⟨180, 36, 8, 8, 50⟩,
  ⟨180, 128, 6, 8, 34⟩,
  ⟨180, 132, 6, 8, 48⟩,
  ⟨180, 144, 6, 8, 48⟩,
  ⟨180, 148, 6, 10, 52⟩,
  ⟨180, 160, 6, 10, 46⟩,
  ⟨180, 164, 6, 10, 50⟩,
  ⟨181, 1, 8, 4, 40⟩,
  ⟨181, 4, 8, 4, 40⟩,
  ⟨181, 5, 8, 6, 62⟩,
  ⟨181, 16, 8, 6, 42⟩,
  ⟨181, 17, 6, 6, 64⟩,
  ⟨181, 20, 6, 6, 66⟩,
  ⟨181, 21, 6, 6, 74⟩,
  ⟨181, 32, 8, 6, 42⟩,
  ⟨181, 33, 6, 6, 66⟩,
  ⟨181, 36, 6, 6, 64⟩,
  ⟨181, 37, 6, 6, 74⟩,
  ⟨181, 128, 6, 8, 38⟩,
  ⟨181, 129, 6, 8, 58⟩,
  ⟨181, 132, 6, 8, 58⟩,
  ⟨181, 133, 6, 8, 66⟩,
  ⟨181, 144, 4, 8, 58⟩,
  ⟨181, 145, 4, 8, 64⟩,
  ⟨181, 148, 4, 8, 66⟩,
  ⟨181, 149, 4, 8, 66⟩,
  ⟨181, 160, 4, 8, 58⟩,
  ⟨181, 161, 4, 8, 66⟩,
  ⟨181, 164, 4, 8, 64⟩,
  ⟨181, 165, 4, 8, 66⟩,
  ⟨182, 2, 6, 6, 38⟩,
  ⟨182, 4, 6, 6, 38⟩,
  ⟨182, 16, 6, 6, 38⟩,
  ⟨182, 18, 6, 6, 58⟩,
  ⟨182, 20, 6, 6, 60⟩,
  ⟨182, 32, 6, 6, 38⟩,
  ⟨182, 34, 6, 8, 56⟩,
  ⟨182, 36, 6, 6, 58⟩,
  ⟨182, 128, 6, 8, 36⟩,
  ⟨182, 130, 6, 8, 56⟩,
  ⟨182, 132, 6, 8, 56⟩,
  ⟨182, 144, 6, 8, 56⟩,
  ⟨182, 146, 4, 8, 66⟩,
  ⟨182, 148, 6, 8, 68⟩,
  ⟨182, 160, 6, 8, 56⟩,
  ⟨182, 162, 4, 8, 62⟩,
  ⟨182, 164, 4, 8, 66⟩]

theorem erdos1011PriceS9A5L7Range179Keys : erdos1011PriceS9A5L7Range179Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range179Domain 179 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range179Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range179Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range179 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range179Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range179Keys erdos1011PriceS9A5L7Range179Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range179
