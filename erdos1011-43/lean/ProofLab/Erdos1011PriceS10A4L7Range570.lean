import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range570Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range570Table : List Erdos1011PriceWitness := [
  ⟨570, 2, 8, 6, 40⟩,
  ⟨570, 8, 8, 8, 40⟩,
  ⟨570, 10, 8, 8, 64⟩,
  ⟨570, 16, 8, 8, 40⟩,
  ⟨570, 18, 8, 8, 64⟩,
  ⟨570, 32, 8, 8, 40⟩,
  ⟨570, 34, 8, 8, 64⟩,
  ⟨570, 40, 8, 8, 64⟩,
  ⟨570, 42, 8, 8, 72⟩,
  ⟨570, 512, 8, 8, 40⟩,
  ⟨570, 514, 8, 8, 64⟩,
  ⟨570, 520, 8, 8, 64⟩,
  ⟨570, 522, 8, 8, 72⟩,
  ⟨570, 528, 8, 8, 64⟩,
  ⟨570, 530, 6, 8, 72⟩,
  ⟨570, 544, 8, 8, 64⟩,
  ⟨570, 546, 8, 8, 72⟩,
  ⟨570, 552, 8, 8, 72⟩,
  ⟨570, 554, 8, 8, 64⟩,
  ⟨571, 1, 8, 6, 48⟩,
  ⟨571, 2, 8, 6, 48⟩,
  ⟨571, 8, 8, 6, 48⟩,
  ⟨571, 9, 8, 8, 80⟩,
  ⟨571, 10, 8, 8, 80⟩,
  ⟨571, 16, 8, 8, 48⟩,
  ⟨571, 17, 6, 8, 78⟩,
  ⟨571, 18, 6, 8, 78⟩,
  ⟨571, 32, 8, 6, 48⟩,
  ⟨571, 33, 8, 8, 80⟩,
  ⟨571, 34, 8, 8, 80⟩,
  ⟨571, 40, 8, 8, 80⟩,
  ⟨571, 41, 6, 8, 96⟩,
  ⟨571, 42, 6, 8, 96⟩,
  ⟨571, 512, 8, 8, 48⟩,
  ⟨571, 513, 6, 8, 78⟩,
  ⟨571, 514, 6, 8, 78⟩,
  ⟨571, 520, 6, 8, 78⟩,
  ⟨571, 521, 6, 8, 90⟩,
  ⟨571, 522, 6, 8, 90⟩,
  ⟨571, 528, 6, 8, 72⟩,
  ⟨571, 529, 6, 8, 84⟩,
  ⟨571, 530, 6, 8, 84⟩,
  ⟨571, 544, 6, 8, 78⟩,
  ⟨571, 545, 6, 8, 90⟩,
  ⟨571, 546, 6, 8, 90⟩,
  ⟨571, 552, 6, 8, 90⟩,
  ⟨571, 553, 6, 8, 90⟩,
  ⟨571, 554, 6, 8, 90⟩,
  ⟨572, 4, 8, 8, 40⟩,
  ⟨572, 8, 8, 8, 40⟩,
  ⟨572, 16, 8, 8, 40⟩,
  ⟨572, 20, 8, 8, 64⟩,
  ⟨572, 32, 8, 8, 40⟩,
  ⟨572, 36, 8, 8, 64⟩,
  ⟨572, 40, 8, 8, 64⟩,
  ⟨572, 512, 8, 8, 40⟩,
  ⟨572, 516, 8, 8, 64⟩,
  ⟨572, 520, 8, 8, 64⟩,
  ⟨572, 528, 8, 8, 64⟩,
  ⟨572, 532, 8, 8, 72⟩,
  ⟨572, 544, 8, 8, 64⟩,
  ⟨572, 548, 8, 8, 72⟩,
  ⟨572, 552, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L7Range570Keys : erdos1011PriceS10A4L7Range570Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range570Domain 570 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range570Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range570Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range570 {R J : Nat}
    (hR : 570 ≤ R ∧ R < 573) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range570Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range570Keys erdos1011PriceS10A4L7Range570Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range570
