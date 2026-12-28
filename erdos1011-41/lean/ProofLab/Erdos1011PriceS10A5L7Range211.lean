import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range211Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range211Table : List Erdos1011PriceWitness := [
  ⟨211, 1, 8, 10, 48⟩,
  ⟨211, 2, 8, 8, 50⟩,
  ⟨211, 16, 10, 6, 48⟩,
  ⟨211, 17, 8, 10, 74⟩,
  ⟨211, 18, 8, 8, 74⟩,
  ⟨211, 64, 10, 8, 48⟩,
  ⟨211, 66, 8, 8, 76⟩,
  ⟨211, 80, 8, 8, 76⟩,
  ⟨211, 82, 8, 10, 86⟩,
  ⟨211, 128, 8, 10, 48⟩,
  ⟨211, 129, 8, 10, 70⟩,
  ⟨211, 130, 8, 10, 72⟩,
  ⟨211, 144, 8, 10, 74⟩,
  ⟨211, 145, 8, 10, 80⟩,
  ⟨211, 146, 8, 10, 82⟩,
  ⟨211, 192, 8, 10, 74⟩,
  ⟨211, 194, 8, 10, 82⟩,
  ⟨211, 208, 8, 10, 84⟩,
  ⟨211, 210, 8, 10, 76⟩,
  ⟨212, 4, 10, 8, 40⟩,
  ⟨212, 16, 10, 8, 38⟩,
  ⟨212, 20, 10, 8, 60⟩,
  ⟨212, 64, 10, 8, 40⟩,
  ⟨212, 68, 10, 8, 60⟩,
  ⟨212, 80, 10, 8, 60⟩,
  ⟨212, 84, 10, 10, 60⟩,
  ⟨212, 128, 8, 10, 38⟩,
  ⟨212, 132, 8, 10, 54⟩,
  ⟨212, 144, 8, 10, 56⟩,
  ⟨212, 148, 8, 10, 56⟩,
  ⟨212, 192, 8, 10, 54⟩,
  ⟨212, 196, 6, 10, 52⟩,
  ⟨212, 208, 8, 10, 56⟩,
  ⟨212, 212, 0, 10, 40⟩,
  ⟨213, 1, 10, 8, 50⟩,
  ⟨213, 4, 10, 6, 48⟩,
  ⟨213, 5, 8, 8, 80⟩,
  ⟨213, 16, 10, 6, 48⟩,
  ⟨213, 17, 8, 8, 78⟩,
  ⟨213, 20, 10, 8, 76⟩,
  ⟨213, 21, 8, 8, 90⟩,
  ⟨213, 64, 10, 8, 50⟩,
  ⟨213, 68, 8, 8, 78⟩,
  ⟨213, 80, 8, 8, 80⟩,
  ⟨213, 84, 8, 8, 90⟩,
  ⟨213, 128, 8, 10, 46⟩,
  ⟨213, 129, 8, 10, 70⟩,
  ⟨213, 132, 8, 10, 72⟩,
  ⟨213, 133, 6, 10, 80⟩,
  ⟨213, 144, 8, 10, 72⟩,
  ⟨213, 145, 6, 10, 80⟩,
  ⟨213, 148, 8, 10, 82⟩,
  ⟨213, 149, 8, 10, 74⟩,
  ⟨213, 192, 8, 10, 70⟩,
  ⟨213, 196, 6, 10, 80⟩,
  ⟨213, 208, 6, 10, 80⟩,
  ⟨213, 212, 8, 10, 74⟩,
  ⟨214, 2, 10, 8, 50⟩,
  ⟨214, 4, 10, 8, 50⟩,
  ⟨214, 16, 10, 6, 48⟩,
  ⟨214, 18, 8, 8, 78⟩,
  ⟨214, 20, 8, 8, 80⟩,
  ⟨214, 64, 10, 6, 48⟩,
  ⟨214, 66, 8, 8, 80⟩,
  ⟨214, 68, 8, 8, 78⟩,
  ⟨214, 80, 10, 8, 76⟩,
  ⟨214, 82, 8, 8, 90⟩,
  ⟨214, 84, 8, 8, 90⟩,
  ⟨214, 128, 8, 10, 46⟩,
  ⟨214, 130, 8, 10, 70⟩,
  ⟨214, 132, 8, 10, 70⟩,
  ⟨214, 144, 8, 10, 72⟩,
  ⟨214, 146, 6, 10, 80⟩,
  ⟨214, 148, 6, 10, 80⟩,
  ⟨214, 192, 8, 10, 72⟩,
  ⟨214, 194, 6, 10, 80⟩,
  ⟨214, 196, 6, 10, 80⟩,
  ⟨214, 208, 8, 10, 82⟩,
  ⟨214, 210, 8, 10, 74⟩,
  ⟨214, 212, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L7Range211Keys : erdos1011PriceS10A5L7Range211Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range211Domain 211 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range211Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range211Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range211 {R J : Nat}
    (hR : 211 ≤ R ∧ R < 215) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range211Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range211Keys erdos1011PriceS10A5L7Range211Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range211
