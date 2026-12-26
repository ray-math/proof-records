import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range179Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range179Table : List Erdos1011PriceWitness := [
  ⟨179, 1, 8, 8, 48⟩,
  ⟨179, 2, 8, 8, 48⟩,
  ⟨179, 16, 8, 8, 48⟩,
  ⟨179, 17, 8, 8, 74⟩,
  ⟨179, 18, 8, 10, 72⟩,
  ⟨179, 32, 8, 8, 48⟩,
  ⟨179, 33, 8, 8, 76⟩,
  ⟨179, 34, 8, 8, 74⟩,
  ⟨179, 128, 8, 10, 46⟩,
  ⟨179, 129, 8, 10, 72⟩,
  ⟨179, 130, 8, 10, 70⟩,
  ⟨179, 144, 8, 10, 70⟩,
  ⟨179, 145, 8, 10, 80⟩,
  ⟨179, 146, 6, 10, 74⟩,
  ⟨179, 160, 8, 10, 72⟩,
  ⟨179, 161, 8, 10, 82⟩,
  ⟨179, 162, 8, 10, 80⟩,
  ⟨180, 4, 10, 8, 38⟩,
  ⟨180, 16, 10, 8, 40⟩,
  ⟨180, 20, 10, 10, 60⟩,
  ⟨180, 32, 10, 10, 40⟩,
  ⟨180, 36, 10, 10, 60⟩,
  ⟨180, 128, 8, 10, 40⟩,
  ⟨180, 132, 8, 10, 58⟩,
  ⟨180, 144, 8, 10, 56⟩,
  ⟨180, 148, 8, 10, 58⟩,
  ⟨180, 160, 8, 10, 54⟩,
  ⟨180, 164, 8, 10, 56⟩,
  ⟨181, 1, 10, 6, 48⟩,
  ⟨181, 4, 10, 6, 48⟩,
  ⟨181, 5, 10, 8, 76⟩,
  ⟨181, 16, 10, 8, 50⟩,
  ⟨181, 17, 8, 8, 78⟩,
  ⟨181, 20, 8, 8, 80⟩,
  ⟨181, 21, 8, 8, 90⟩,
  ⟨181, 32, 10, 8, 50⟩,
  ⟨181, 33, 8, 8, 80⟩,
  ⟨181, 36, 8, 8, 78⟩,
  ⟨181, 37, 8, 8, 90⟩,
  ⟨181, 128, 8, 10, 46⟩,
  ⟨181, 129, 8, 10, 72⟩,
  ⟨181, 132, 8, 10, 72⟩,
  ⟨181, 133, 8, 10, 82⟩,
  ⟨181, 144, 8, 10, 70⟩,
  ⟨181, 145, 6, 10, 80⟩,
  ⟨181, 148, 6, 10, 80⟩,
  ⟨181, 149, 8, 10, 74⟩,
  ⟨181, 160, 8, 10, 70⟩,
  ⟨181, 161, 6, 10, 80⟩,
  ⟨181, 164, 6, 10, 80⟩,
  ⟨181, 165, 8, 10, 74⟩,
  ⟨182, 2, 8, 8, 48⟩,
  ⟨182, 4, 8, 8, 48⟩,
  ⟨182, 16, 8, 8, 48⟩,
  ⟨182, 18, 8, 8, 74⟩,
  ⟨182, 20, 8, 8, 76⟩,
  ⟨182, 32, 8, 8, 48⟩,
  ⟨182, 34, 8, 10, 72⟩,
  ⟨182, 36, 8, 8, 74⟩,
  ⟨182, 128, 8, 10, 46⟩,
  ⟨182, 130, 8, 10, 70⟩,
  ⟨182, 132, 8, 10, 72⟩,
  ⟨182, 144, 8, 10, 72⟩,
  ⟨182, 146, 8, 10, 80⟩,
  ⟨182, 148, 8, 10, 82⟩,
  ⟨182, 160, 8, 10, 70⟩,
  ⟨182, 162, 6, 10, 74⟩,
  ⟨182, 164, 8, 10, 80⟩]

theorem erdos1011PriceS10A5L7Range179Keys : erdos1011PriceS10A5L7Range179Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range179Domain 179 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range179Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range179Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range179 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range179Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range179Keys erdos1011PriceS10A5L7Range179Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range179
