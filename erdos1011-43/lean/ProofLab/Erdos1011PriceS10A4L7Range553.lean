import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range553Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range553Table : List Erdos1011PriceWitness := [
  ⟨553, 1, 8, 8, 32⟩,
  ⟨553, 8, 8, 8, 32⟩,
  ⟨553, 9, 8, 8, 48⟩,
  ⟨553, 32, 8, 8, 32⟩,
  ⟨553, 33, 8, 8, 48⟩,
  ⟨553, 40, 8, 8, 48⟩,
  ⟨553, 41, 8, 8, 48⟩,
  ⟨553, 512, 8, 8, 32⟩,
  ⟨553, 513, 8, 8, 48⟩,
  ⟨553, 520, 8, 8, 48⟩,
  ⟨553, 521, 6, 8, 46⟩,
  ⟨553, 544, 8, 8, 48⟩,
  ⟨553, 545, 8, 8, 48⟩,
  ⟨553, 552, 8, 8, 48⟩,
  ⟨553, 553, 0, 8, 32⟩,
  ⟨554, 2, 8, 8, 32⟩,
  ⟨554, 8, 8, 8, 32⟩,
  ⟨554, 10, 8, 8, 48⟩,
  ⟨554, 32, 8, 8, 32⟩,
  ⟨554, 34, 8, 8, 48⟩,
  ⟨554, 40, 8, 8, 48⟩,
  ⟨554, 42, 8, 8, 48⟩,
  ⟨554, 512, 8, 8, 32⟩,
  ⟨554, 514, 8, 8, 48⟩,
  ⟨554, 520, 8, 8, 48⟩,
  ⟨554, 522, 8, 8, 48⟩,
  ⟨554, 544, 8, 8, 48⟩,
  ⟨554, 546, 6, 8, 46⟩,
  ⟨554, 552, 8, 8, 48⟩,
  ⟨554, 554, 0, 8, 32⟩,
  ⟨555, 1, 8, 8, 40⟩,
  ⟨555, 2, 8, 8, 40⟩,
  ⟨555, 8, 8, 6, 40⟩,
  ⟨555, 9, 8, 8, 64⟩,
  ⟨555, 10, 8, 8, 64⟩,
  ⟨555, 32, 8, 6, 40⟩,
  ⟨555, 33, 8, 8, 64⟩,
  ⟨555, 34, 8, 8, 64⟩,
  ⟨555, 40, 8, 8, 64⟩,
  ⟨555, 41, 8, 8, 72⟩,
  ⟨555, 42, 8, 8, 72⟩,
  ⟨555, 512, 8, 8, 40⟩,
  ⟨555, 513, 6, 8, 64⟩,
  ⟨555, 514, 6, 8, 64⟩,
  ⟨555, 520, 8, 8, 64⟩,
  ⟨555, 521, 6, 8, 70⟩,
  ⟨555, 522, 6, 8, 70⟩,
  ⟨555, 544, 8, 8, 64⟩,
  ⟨555, 545, 6, 8, 70⟩,
  ⟨555, 546, 6, 8, 70⟩,
  ⟨555, 552, 8, 8, 72⟩,
  ⟨555, 553, 6, 8, 64⟩,
  ⟨555, 554, 6, 8, 64⟩,
  ⟨556, 4, 8, 8, 32⟩,
  ⟨556, 8, 8, 8, 32⟩,
  ⟨556, 32, 8, 8, 32⟩,
  ⟨556, 36, 8, 8, 48⟩,
  ⟨556, 40, 8, 8, 48⟩,
  ⟨556, 512, 8, 8, 32⟩,
  ⟨556, 516, 8, 8, 48⟩,
  ⟨556, 520, 8, 8, 48⟩,
  ⟨556, 544, 8, 8, 48⟩,
  ⟨556, 548, 8, 8, 48⟩,
  ⟨556, 552, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range553Keys : erdos1011PriceS10A4L7Range553Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range553Domain 553 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range553Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range553Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range553 {R J : Nat}
    (hR : 553 ≤ R ∧ R < 557) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range553Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range553Keys erdos1011PriceS10A4L7Range553Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range553
