import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range997J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (708 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range997J1Table : List Erdos1011PriceWitness := [
  ⟨997, 708, 4, 8, 88⟩,
  ⟨997, 736, 2, 8, 78⟩,
  ⟨997, 768, 4, 6, 68⟩,
  ⟨997, 769, 4, 6, 84⟩,
  ⟨997, 772, 4, 6, 84⟩,
  ⟨997, 773, 4, 8, 92⟩,
  ⟨997, 800, 4, 8, 80⟩,
  ⟨997, 801, 4, 8, 88⟩,
  ⟨997, 804, 4, 8, 88⟩,
  ⟨997, 832, 4, 8, 80⟩,
  ⟨997, 833, 4, 8, 88⟩,
  ⟨997, 836, 4, 8, 88⟩,
  ⟨997, 864, 2, 8, 78⟩,
  ⟨997, 896, 4, 8, 80⟩,
  ⟨997, 897, 4, 8, 88⟩,
  ⟨997, 900, 4, 8, 88⟩,
  ⟨997, 928, 2, 8, 78⟩,
  ⟨997, 960, 2, 8, 78⟩]

theorem erdos1011PriceS10A4L5Range997J1Keys : erdos1011PriceS10A4L5Range997J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range997J1Domain 997 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range997J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range997J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range997J1 {R J : Nat}
    (hR : 997 ≤ R ∧ R < 998) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 708 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range997J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range997J1Keys erdos1011PriceS10A4L5Range997J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range997J1
