import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range211Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range211Table : List Erdos1011PriceWitness := [
  ⟨211, 1, 8, 8, 40⟩,
  ⟨211, 2, 8, 8, 40⟩,
  ⟨211, 16, 8, 6, 40⟩,
  ⟨211, 17, 8, 8, 64⟩,
  ⟨211, 18, 8, 8, 64⟩,
  ⟨211, 64, 8, 8, 40⟩,
  ⟨211, 66, 8, 8, 64⟩,
  ⟨211, 80, 8, 8, 64⟩,
  ⟨211, 82, 8, 8, 72⟩,
  ⟨211, 128, 8, 8, 40⟩,
  ⟨211, 129, 8, 8, 64⟩,
  ⟨211, 130, 8, 8, 64⟩,
  ⟨211, 144, 8, 8, 64⟩,
  ⟨211, 145, 6, 8, 72⟩,
  ⟨211, 146, 8, 8, 72⟩,
  ⟨211, 192, 8, 8, 64⟩,
  ⟨211, 194, 8, 8, 72⟩,
  ⟨211, 208, 8, 8, 72⟩,
  ⟨211, 210, 8, 8, 64⟩,
  ⟨212, 4, 8, 8, 32⟩,
  ⟨212, 16, 8, 8, 32⟩,
  ⟨212, 20, 8, 8, 48⟩,
  ⟨212, 64, 8, 8, 32⟩,
  ⟨212, 68, 8, 8, 48⟩,
  ⟨212, 80, 8, 8, 48⟩,
  ⟨212, 84, 8, 8, 48⟩,
  ⟨212, 128, 8, 8, 32⟩,
  ⟨212, 132, 8, 8, 48⟩,
  ⟨212, 144, 8, 8, 48⟩,
  ⟨212, 148, 8, 8, 48⟩,
  ⟨212, 192, 8, 8, 48⟩,
  ⟨212, 196, 6, 8, 46⟩,
  ⟨212, 208, 8, 8, 48⟩,
  ⟨212, 212, 0, 8, 32⟩,
  ⟨213, 1, 8, 8, 40⟩,
  ⟨213, 4, 8, 6, 40⟩,
  ⟨213, 5, 8, 8, 64⟩,
  ⟨213, 16, 8, 6, 40⟩,
  ⟨213, 17, 8, 8, 64⟩,
  ⟨213, 20, 8, 8, 64⟩,
  ⟨213, 21, 8, 8, 72⟩,
  ⟨213, 64, 8, 8, 40⟩,
  ⟨213, 68, 8, 8, 64⟩,
  ⟨213, 80, 8, 8, 64⟩,
  ⟨213, 84, 8, 8, 72⟩,
  ⟨213, 128, 8, 8, 40⟩,
  ⟨213, 129, 6, 8, 64⟩,
  ⟨213, 132, 8, 8, 64⟩,
  ⟨213, 133, 6, 8, 70⟩,
  ⟨213, 144, 8, 8, 64⟩,
  ⟨213, 145, 6, 8, 70⟩,
  ⟨213, 148, 8, 8, 72⟩,
  ⟨213, 149, 6, 8, 64⟩,
  ⟨213, 192, 6, 8, 64⟩,
  ⟨213, 196, 6, 8, 70⟩,
  ⟨213, 208, 6, 8, 70⟩,
  ⟨213, 212, 6, 8, 64⟩,
  ⟨214, 2, 8, 8, 40⟩,
  ⟨214, 4, 8, 8, 40⟩,
  ⟨214, 16, 8, 6, 40⟩,
  ⟨214, 18, 8, 8, 64⟩,
  ⟨214, 20, 8, 8, 64⟩,
  ⟨214, 64, 8, 6, 40⟩,
  ⟨214, 66, 8, 8, 64⟩,
  ⟨214, 68, 8, 8, 64⟩,
  ⟨214, 80, 8, 8, 64⟩,
  ⟨214, 82, 8, 8, 72⟩,
  ⟨214, 84, 8, 8, 72⟩,
  ⟨214, 128, 8, 8, 40⟩,
  ⟨214, 130, 6, 8, 64⟩,
  ⟨214, 132, 6, 8, 64⟩,
  ⟨214, 144, 8, 8, 64⟩,
  ⟨214, 146, 6, 8, 70⟩,
  ⟨214, 148, 6, 8, 70⟩,
  ⟨214, 192, 8, 8, 64⟩,
  ⟨214, 194, 6, 8, 70⟩,
  ⟨214, 196, 6, 8, 70⟩,
  ⟨214, 208, 8, 8, 72⟩,
  ⟨214, 210, 6, 8, 64⟩,
  ⟨214, 212, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range211Keys : erdos1011PriceS10A4L7Range211Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range211Domain 211 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range211Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range211Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range211 {R J : Nat}
    (hR : 211 ≤ R ∧ R < 215) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range211Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range211Keys erdos1011PriceS10A4L7Range211Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range211
