import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range569Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range569Table : List Erdos1011PriceWitness := [
  ⟨569, 1, 8, 8, 40⟩,
  ⟨569, 8, 8, 8, 40⟩,
  ⟨569, 9, 8, 8, 64⟩,
  ⟨569, 16, 8, 8, 40⟩,
  ⟨569, 32, 8, 8, 40⟩,
  ⟨569, 33, 8, 8, 64⟩,
  ⟨569, 40, 8, 8, 64⟩,
  ⟨569, 41, 8, 8, 72⟩,
  ⟨569, 48, 8, 8, 64⟩,
  ⟨569, 512, 8, 8, 40⟩,
  ⟨569, 513, 8, 8, 64⟩,
  ⟨569, 520, 8, 8, 64⟩,
  ⟨569, 521, 8, 8, 72⟩,
  ⟨569, 528, 8, 8, 64⟩,
  ⟨569, 544, 8, 8, 64⟩,
  ⟨569, 545, 8, 8, 72⟩,
  ⟨569, 552, 8, 8, 72⟩,
  ⟨569, 553, 8, 8, 64⟩,
  ⟨569, 560, 8, 8, 72⟩,
  ⟨570, 2, 8, 6, 40⟩,
  ⟨570, 8, 8, 8, 40⟩,
  ⟨570, 10, 8, 8, 64⟩,
  ⟨570, 16, 8, 8, 40⟩,
  ⟨570, 18, 8, 8, 64⟩,
  ⟨570, 32, 8, 8, 40⟩,
  ⟨570, 34, 8, 8, 64⟩,
  ⟨570, 40, 8, 8, 64⟩,
  ⟨570, 42, 8, 8, 72⟩,
  ⟨570, 48, 8, 8, 64⟩,
  ⟨570, 50, 8, 8, 72⟩,
  ⟨570, 512, 8, 8, 40⟩,
  ⟨570, 514, 8, 8, 64⟩,
  ⟨570, 520, 8, 8, 64⟩,
  ⟨570, 522, 8, 8, 72⟩,
  ⟨570, 528, 8, 8, 64⟩,
  ⟨570, 530, 8, 8, 72⟩,
  ⟨570, 544, 8, 8, 64⟩,
  ⟨570, 546, 8, 8, 72⟩,
  ⟨570, 552, 6, 8, 70⟩,
  ⟨570, 554, 6, 8, 64⟩,
  ⟨570, 560, 6, 8, 70⟩,
  ⟨570, 562, 6, 8, 64⟩,
  ⟨571, 1, 8, 8, 48⟩,
  ⟨571, 2, 8, 6, 48⟩,
  ⟨571, 8, 8, 6, 48⟩,
  ⟨571, 9, 8, 8, 80⟩,
  ⟨571, 10, 8, 8, 80⟩,
  ⟨571, 16, 8, 8, 48⟩,
  ⟨571, 18, 8, 8, 80⟩,
  ⟨571, 32, 8, 8, 48⟩,
  ⟨571, 33, 8, 8, 80⟩,
  ⟨571, 34, 8, 8, 80⟩,
  ⟨571, 40, 8, 8, 80⟩,
  ⟨571, 41, 6, 8, 96⟩,
  ⟨571, 42, 8, 8, 96⟩,
  ⟨571, 48, 8, 8, 80⟩,
  ⟨571, 50, 6, 8, 96⟩,
  ⟨571, 512, 8, 8, 48⟩,
  ⟨571, 513, 8, 8, 80⟩,
  ⟨571, 514, 8, 8, 80⟩,
  ⟨571, 520, 8, 8, 80⟩,
  ⟨571, 521, 6, 8, 96⟩,
  ⟨571, 522, 8, 8, 96⟩,
  ⟨571, 528, 8, 8, 80⟩,
  ⟨571, 530, 6, 8, 96⟩,
  ⟨571, 544, 8, 8, 80⟩,
  ⟨571, 545, 6, 8, 90⟩,
  ⟨571, 546, 6, 8, 96⟩,
  ⟨571, 552, 6, 8, 96⟩,
  ⟨571, 553, 6, 8, 90⟩,
  ⟨571, 554, 6, 8, 96⟩,
  ⟨571, 560, 6, 8, 90⟩,
  ⟨571, 562, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range569Keys : erdos1011PriceS10A4L5Range569Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range569Domain 569 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range569Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range569Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range569 {R J : Nat}
    (hR : 569 ≤ R ∧ R < 572) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range569Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range569Keys erdos1011PriceS10A4L5Range569Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range569
