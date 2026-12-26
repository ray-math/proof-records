import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range179Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range179Table : List Erdos1011PriceWitness := [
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
  ⟨179, 130, 6, 8, 54⟩,
  ⟨179, 144, 6, 8, 54⟩,
  ⟨179, 145, 4, 8, 62⟩,
  ⟨179, 146, 4, 8, 56⟩,
  ⟨179, 160, 6, 8, 56⟩,
  ⟨179, 161, 6, 8, 64⟩,
  ⟨179, 162, 4, 8, 62⟩,
  ⟨180, 4, 8, 6, 30⟩,
  ⟨180, 16, 8, 6, 32⟩,
  ⟨180, 20, 8, 8, 48⟩,
  ⟨180, 32, 8, 8, 32⟩,
  ⟨180, 36, 8, 8, 48⟩,
  ⟨180, 128, 6, 8, 32⟩,
  ⟨180, 132, 6, 8, 46⟩,
  ⟨180, 144, 6, 8, 44⟩,
  ⟨180, 148, 6, 8, 46⟩,
  ⟨180, 160, 6, 8, 42⟩,
  ⟨180, 164, 6, 8, 44⟩,
  ⟨181, 1, 8, 4, 38⟩,
  ⟨181, 4, 8, 4, 38⟩,
  ⟨181, 5, 6, 6, 60⟩,
  ⟨181, 16, 8, 6, 40⟩,
  ⟨181, 17, 6, 6, 60⟩,
  ⟨181, 20, 6, 6, 62⟩,
  ⟨181, 21, 6, 6, 70⟩,
  ⟨181, 32, 8, 6, 40⟩,
  ⟨181, 33, 6, 6, 62⟩,
  ⟨181, 36, 6, 6, 60⟩,
  ⟨181, 37, 6, 6, 70⟩,
  ⟨181, 128, 6, 8, 36⟩,
  ⟨181, 129, 6, 8, 56⟩,
  ⟨181, 132, 6, 8, 56⟩,
  ⟨181, 133, 6, 8, 64⟩,
  ⟨181, 144, 4, 8, 54⟩,
  ⟨181, 145, 4, 8, 60⟩,
  ⟨181, 148, 4, 8, 60⟩,
  ⟨181, 149, 4, 8, 58⟩,
  ⟨181, 160, 4, 8, 54⟩,
  ⟨181, 161, 4, 8, 60⟩,
  ⟨181, 164, 4, 8, 60⟩,
  ⟨181, 165, 4, 8, 58⟩,
  ⟨182, 2, 6, 6, 38⟩,
  ⟨182, 4, 6, 6, 38⟩,
  ⟨182, 16, 6, 6, 38⟩,
  ⟨182, 18, 6, 6, 58⟩,
  ⟨182, 20, 6, 6, 60⟩,
  ⟨182, 32, 6, 6, 38⟩,
  ⟨182, 34, 6, 8, 56⟩,
  ⟨182, 36, 6, 6, 58⟩,
  ⟨182, 128, 6, 8, 36⟩,
  ⟨182, 130, 6, 8, 54⟩,
  ⟨182, 132, 6, 8, 56⟩,
  ⟨182, 144, 6, 8, 56⟩,
  ⟨182, 146, 4, 8, 62⟩,
  ⟨182, 148, 6, 8, 64⟩,
  ⟨182, 160, 6, 8, 54⟩,
  ⟨182, 162, 4, 8, 56⟩,
  ⟨182, 164, 4, 8, 62⟩]

theorem erdos1011PriceS9A4L7Range179Keys : erdos1011PriceS9A4L7Range179Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range179Domain 179 4 := by decide +kernel

theorem erdos1011PriceS9A4L7Range179Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range179Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range179 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range179Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range179Keys erdos1011PriceS9A4L7Range179Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range179
