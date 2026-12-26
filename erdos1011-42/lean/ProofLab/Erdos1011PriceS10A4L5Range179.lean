import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range179Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range179Table : List Erdos1011PriceWitness := [
  ⟨179, 1, 8, 8, 40⟩,
  ⟨179, 2, 8, 8, 40⟩,
  ⟨179, 16, 8, 8, 40⟩,
  ⟨179, 18, 8, 8, 64⟩,
  ⟨179, 32, 8, 8, 40⟩,
  ⟨179, 33, 8, 8, 64⟩,
  ⟨179, 34, 8, 8, 64⟩,
  ⟨179, 48, 8, 8, 64⟩,
  ⟨179, 50, 8, 8, 72⟩,
  ⟨179, 128, 8, 8, 40⟩,
  ⟨179, 129, 8, 8, 64⟩,
  ⟨179, 130, 8, 8, 64⟩,
  ⟨179, 144, 8, 8, 64⟩,
  ⟨179, 146, 8, 8, 72⟩,
  ⟨179, 160, 8, 8, 64⟩,
  ⟨179, 161, 8, 8, 72⟩,
  ⟨179, 162, 8, 8, 72⟩,
  ⟨179, 176, 8, 8, 72⟩,
  ⟨179, 178, 8, 8, 64⟩,
  ⟨180, 4, 8, 8, 32⟩,
  ⟨180, 16, 8, 8, 32⟩,
  ⟨180, 20, 8, 8, 48⟩,
  ⟨180, 32, 8, 8, 32⟩,
  ⟨180, 36, 8, 8, 48⟩,
  ⟨180, 48, 8, 8, 48⟩,
  ⟨180, 52, 8, 8, 48⟩,
  ⟨180, 128, 8, 8, 32⟩,
  ⟨180, 132, 8, 8, 48⟩,
  ⟨180, 144, 8, 8, 48⟩,
  ⟨180, 148, 8, 8, 48⟩,
  ⟨180, 160, 8, 8, 48⟩,
  ⟨180, 164, 8, 8, 48⟩,
  ⟨180, 176, 8, 8, 48⟩,
  ⟨180, 180, 0, 8, 32⟩,
  ⟨181, 1, 8, 8, 40⟩,
  ⟨181, 4, 8, 6, 40⟩,
  ⟨181, 5, 8, 8, 64⟩,
  ⟨181, 16, 8, 8, 40⟩,
  ⟨181, 20, 8, 8, 64⟩,
  ⟨181, 32, 8, 8, 40⟩,
  ⟨181, 33, 8, 8, 64⟩,
  ⟨181, 36, 8, 8, 64⟩,
  ⟨181, 37, 8, 8, 72⟩,
  ⟨181, 48, 8, 8, 64⟩,
  ⟨181, 52, 8, 8, 72⟩,
  ⟨181, 128, 8, 8, 40⟩,
  ⟨181, 129, 8, 8, 64⟩,
  ⟨181, 132, 8, 8, 64⟩,
  ⟨181, 133, 8, 8, 72⟩,
  ⟨181, 144, 8, 8, 64⟩,
  ⟨181, 148, 8, 8, 72⟩,
  ⟨181, 160, 8, 8, 64⟩,
  ⟨181, 161, 6, 8, 70⟩,
  ⟨181, 164, 8, 8, 72⟩,
  ⟨181, 165, 6, 8, 64⟩,
  ⟨181, 176, 6, 8, 70⟩,
  ⟨181, 180, 6, 8, 64⟩,
  ⟨182, 2, 8, 8, 40⟩,
  ⟨182, 4, 8, 8, 40⟩,
  ⟨182, 16, 8, 6, 40⟩,
  ⟨182, 18, 8, 8, 64⟩,
  ⟨182, 20, 8, 8, 64⟩,
  ⟨182, 32, 8, 8, 40⟩,
  ⟨182, 34, 8, 8, 64⟩,
  ⟨182, 36, 8, 8, 64⟩,
  ⟨182, 48, 8, 8, 64⟩,
  ⟨182, 50, 8, 8, 72⟩,
  ⟨182, 52, 8, 8, 72⟩,
  ⟨182, 128, 8, 8, 40⟩,
  ⟨182, 130, 8, 8, 64⟩,
  ⟨182, 132, 8, 8, 64⟩,
  ⟨182, 144, 8, 8, 64⟩,
  ⟨182, 146, 8, 8, 72⟩,
  ⟨182, 148, 8, 8, 72⟩,
  ⟨182, 160, 8, 8, 64⟩,
  ⟨182, 162, 6, 8, 70⟩,
  ⟨182, 164, 6, 8, 70⟩,
  ⟨182, 176, 8, 8, 72⟩,
  ⟨182, 178, 6, 8, 64⟩,
  ⟨182, 180, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range179Keys : erdos1011PriceS10A4L5Range179Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range179Domain 179 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range179Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range179Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range179 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range179Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range179Keys erdos1011PriceS10A4L5Range179Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range179
