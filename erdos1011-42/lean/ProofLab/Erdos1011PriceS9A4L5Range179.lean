import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range179Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range179Table : List Erdos1011PriceWitness := [
  ⟨179, 1, 8, 8, 40⟩,
  ⟨179, 2, 8, 6, 40⟩,
  ⟨179, 16, 8, 6, 40⟩,
  ⟨179, 18, 6, 8, 64⟩,
  ⟨179, 32, 8, 8, 40⟩,
  ⟨179, 33, 6, 8, 60⟩,
  ⟨179, 34, 6, 8, 62⟩,
  ⟨179, 48, 6, 8, 62⟩,
  ⟨179, 50, 6, 8, 68⟩,
  ⟨179, 128, 8, 8, 40⟩,
  ⟨179, 129, 6, 8, 60⟩,
  ⟨179, 130, 6, 8, 62⟩,
  ⟨179, 144, 6, 8, 62⟩,
  ⟨179, 146, 6, 8, 68⟩,
  ⟨179, 160, 6, 8, 60⟩,
  ⟨179, 161, 6, 8, 64⟩,
  ⟨179, 162, 6, 8, 66⟩,
  ⟨179, 176, 6, 8, 66⟩,
  ⟨179, 178, 6, 8, 60⟩,
  ⟨180, 4, 8, 6, 32⟩,
  ⟨180, 16, 8, 6, 32⟩,
  ⟨180, 20, 8, 8, 48⟩,
  ⟨180, 32, 8, 8, 32⟩,
  ⟨180, 36, 8, 8, 48⟩,
  ⟨180, 48, 8, 8, 48⟩,
  ⟨180, 52, 8, 8, 48⟩,
  ⟨180, 128, 8, 8, 32⟩,
  ⟨180, 132, 8, 8, 48⟩,
  ⟨180, 144, 8, 8, 48⟩,
  ⟨180, 148, 8, 8, 48⟩,
  ⟨180, 160, 6, 8, 44⟩,
  ⟨180, 164, 6, 8, 44⟩,
  ⟨180, 176, 6, 8, 44⟩,
  ⟨180, 180, 0, 8, 32⟩,
  ⟨181, 1, 8, 6, 40⟩,
  ⟨181, 4, 8, 4, 38⟩,
  ⟨181, 5, 8, 6, 64⟩,
  ⟨181, 16, 8, 6, 40⟩,
  ⟨181, 20, 8, 6, 64⟩,
  ⟨181, 32, 8, 8, 40⟩,
  ⟨181, 33, 6, 8, 62⟩,
  ⟨181, 36, 6, 8, 64⟩,
  ⟨181, 37, 6, 8, 70⟩,
  ⟨181, 48, 6, 8, 62⟩,
  ⟨181, 52, 6, 8, 70⟩,
  ⟨181, 128, 8, 8, 40⟩,
  ⟨181, 129, 6, 8, 62⟩,
  ⟨181, 132, 6, 8, 64⟩,
  ⟨181, 133, 6, 8, 70⟩,
  ⟨181, 144, 6, 8, 62⟩,
  ⟨181, 148, 6, 8, 70⟩,
  ⟨181, 160, 6, 8, 56⟩,
  ⟨181, 161, 4, 8, 60⟩,
  ⟨181, 164, 6, 8, 64⟩,
  ⟨181, 165, 4, 8, 58⟩,
  ⟨181, 176, 4, 8, 60⟩,
  ⟨181, 180, 4, 8, 58⟩,
  ⟨182, 2, 8, 6, 40⟩,
  ⟨182, 4, 8, 6, 40⟩,
  ⟨182, 16, 8, 4, 38⟩,
  ⟨182, 18, 8, 6, 64⟩,
  ⟨182, 20, 8, 6, 64⟩,
  ⟨182, 32, 8, 8, 40⟩,
  ⟨182, 34, 6, 8, 62⟩,
  ⟨182, 36, 6, 8, 62⟩,
  ⟨182, 48, 6, 8, 64⟩,
  ⟨182, 50, 6, 8, 70⟩,
  ⟨182, 52, 6, 8, 70⟩,
  ⟨182, 128, 8, 8, 40⟩,
  ⟨182, 130, 6, 8, 62⟩,
  ⟨182, 132, 6, 8, 62⟩,
  ⟨182, 144, 6, 8, 64⟩,
  ⟨182, 146, 6, 8, 70⟩,
  ⟨182, 148, 6, 8, 70⟩,
  ⟨182, 160, 6, 8, 56⟩,
  ⟨182, 162, 4, 8, 60⟩,
  ⟨182, 164, 4, 8, 60⟩,
  ⟨182, 176, 6, 8, 64⟩,
  ⟨182, 178, 4, 8, 58⟩,
  ⟨182, 180, 4, 8, 58⟩]

theorem erdos1011PriceS9A4L5Range179Keys : erdos1011PriceS9A4L5Range179Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range179Domain 179 4 := by decide +kernel

theorem erdos1011PriceS9A4L5Range179Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range179Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range179 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range179Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range179Keys erdos1011PriceS9A4L5Range179Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range179
