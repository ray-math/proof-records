import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range591Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range591Table : List Erdos1011PriceWitness := [
  ⟨591, 1, 8, 8, 48⟩,
  ⟨591, 2, 8, 8, 48⟩,
  ⟨591, 4, 8, 8, 48⟩,
  ⟨591, 5, 6, 8, 76⟩,
  ⟨591, 8, 8, 6, 48⟩,
  ⟨591, 9, 6, 8, 78⟩,
  ⟨591, 10, 6, 8, 78⟩,
  ⟨591, 64, 8, 6, 48⟩,
  ⟨591, 66, 6, 8, 78⟩,
  ⟨591, 68, 6, 8, 78⟩,
  ⟨591, 72, 6, 8, 80⟩,
  ⟨591, 74, 6, 8, 90⟩,
  ⟨591, 512, 8, 8, 48⟩,
  ⟨591, 513, 6, 8, 76⟩,
  ⟨591, 514, 6, 8, 76⟩,
  ⟨591, 516, 6, 8, 76⟩,
  ⟨591, 517, 6, 8, 86⟩,
  ⟨591, 520, 6, 8, 78⟩,
  ⟨591, 521, 6, 8, 88⟩,
  ⟨591, 522, 6, 8, 88⟩,
  ⟨591, 576, 6, 8, 78⟩,
  ⟨591, 578, 6, 8, 88⟩,
  ⟨591, 580, 6, 8, 88⟩,
  ⟨591, 584, 6, 8, 90⟩,
  ⟨591, 586, 6, 8, 88⟩,
  ⟨592, 16, 8, 8, 24⟩,
  ⟨592, 64, 8, 8, 24⟩,
  ⟨592, 80, 8, 8, 32⟩,
  ⟨592, 512, 8, 8, 24⟩,
  ⟨592, 528, 8, 8, 32⟩,
  ⟨592, 576, 8, 8, 32⟩,
  ⟨592, 592, 0, 8, 24⟩,
  ⟨593, 1, 8, 8, 32⟩,
  ⟨593, 16, 8, 8, 32⟩,
  ⟨593, 17, 8, 8, 48⟩,
  ⟨593, 64, 8, 8, 32⟩,
  ⟨593, 80, 8, 8, 48⟩,
  ⟨593, 512, 8, 8, 32⟩,
  ⟨593, 513, 8, 8, 48⟩,
  ⟨593, 528, 8, 8, 48⟩,
  ⟨593, 529, 8, 8, 48⟩,
  ⟨593, 576, 8, 8, 48⟩,
  ⟨593, 592, 8, 8, 48⟩,
  ⟨594, 2, 8, 8, 32⟩,
  ⟨594, 16, 8, 8, 32⟩,
  ⟨594, 18, 8, 8, 48⟩,
  ⟨594, 64, 8, 8, 32⟩,
  ⟨594, 66, 8, 8, 48⟩,
  ⟨594, 80, 8, 8, 48⟩,
  ⟨594, 82, 8, 8, 48⟩,
  ⟨594, 512, 8, 8, 32⟩,
  ⟨594, 514, 8, 8, 48⟩,
  ⟨594, 528, 8, 8, 48⟩,
  ⟨594, 530, 6, 8, 46⟩,
  ⟨594, 576, 8, 8, 48⟩,
  ⟨594, 578, 8, 8, 48⟩,
  ⟨594, 592, 8, 8, 48⟩,
  ⟨594, 594, 0, 8, 32⟩,
  ⟨595, 1, 8, 8, 40⟩,
  ⟨595, 2, 8, 8, 40⟩,
  ⟨595, 16, 8, 6, 40⟩,
  ⟨595, 17, 8, 8, 64⟩,
  ⟨595, 18, 8, 8, 64⟩,
  ⟨595, 64, 8, 8, 40⟩,
  ⟨595, 66, 8, 8, 64⟩,
  ⟨595, 80, 8, 8, 64⟩,
  ⟨595, 82, 8, 8, 72⟩,
  ⟨595, 512, 8, 8, 40⟩,
  ⟨595, 513, 8, 8, 64⟩,
  ⟨595, 514, 8, 8, 64⟩,
  ⟨595, 528, 8, 8, 64⟩,
  ⟨595, 529, 6, 8, 72⟩,
  ⟨595, 530, 8, 8, 72⟩,
  ⟨595, 576, 8, 8, 64⟩,
  ⟨595, 578, 8, 8, 72⟩,
  ⟨595, 592, 8, 8, 72⟩,
  ⟨595, 594, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range591Keys : erdos1011PriceS10A4L7Range591Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range591Domain 591 5 := by decide +kernel

theorem erdos1011PriceS10A4L7Range591Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range591Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range591 {R J : Nat}
    (hR : 591 ≤ R ∧ R < 596) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range591Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range591Keys erdos1011PriceS10A4L7Range591Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range591
