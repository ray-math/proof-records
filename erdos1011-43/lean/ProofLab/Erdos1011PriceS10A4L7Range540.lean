import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range540Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range540Table : List Erdos1011PriceWitness := [
  ⟨540, 4, 8, 8, 32⟩,
  ⟨540, 8, 8, 8, 32⟩,
  ⟨540, 16, 8, 8, 32⟩,
  ⟨540, 20, 8, 8, 48⟩,
  ⟨540, 512, 8, 8, 32⟩,
  ⟨540, 516, 8, 8, 48⟩,
  ⟨540, 520, 8, 8, 48⟩,
  ⟨540, 528, 8, 8, 48⟩,
  ⟨540, 532, 8, 8, 48⟩,
  ⟨541, 1, 8, 6, 40⟩,
  ⟨541, 4, 8, 8, 40⟩,
  ⟨541, 5, 8, 8, 64⟩,
  ⟨541, 8, 8, 8, 40⟩,
  ⟨541, 9, 8, 8, 64⟩,
  ⟨541, 16, 8, 8, 40⟩,
  ⟨541, 17, 8, 8, 64⟩,
  ⟨541, 20, 8, 8, 64⟩,
  ⟨541, 21, 8, 8, 72⟩,
  ⟨541, 512, 8, 8, 40⟩,
  ⟨541, 513, 8, 8, 64⟩,
  ⟨541, 516, 8, 8, 64⟩,
  ⟨541, 517, 8, 8, 72⟩,
  ⟨541, 520, 8, 8, 64⟩,
  ⟨541, 521, 6, 8, 72⟩,
  ⟨541, 528, 8, 8, 64⟩,
  ⟨541, 529, 8, 8, 72⟩,
  ⟨541, 532, 8, 8, 72⟩,
  ⟨541, 533, 8, 8, 64⟩,
  ⟨542, 2, 8, 8, 40⟩,
  ⟨542, 4, 8, 8, 40⟩,
  ⟨542, 8, 8, 8, 40⟩,
  ⟨542, 10, 8, 8, 64⟩,
  ⟨542, 16, 8, 8, 40⟩,
  ⟨542, 18, 8, 8, 64⟩,
  ⟨542, 20, 8, 8, 64⟩,
  ⟨542, 512, 8, 8, 40⟩,
  ⟨542, 514, 8, 8, 64⟩,
  ⟨542, 516, 8, 8, 64⟩,
  ⟨542, 520, 8, 8, 64⟩,
  ⟨542, 522, 8, 8, 72⟩,
  ⟨542, 528, 8, 8, 64⟩,
  ⟨542, 530, 8, 8, 72⟩,
  ⟨542, 532, 8, 8, 72⟩,
  ⟨543, 1, 8, 6, 48⟩,
  ⟨543, 2, 8, 8, 48⟩,
  ⟨543, 4, 8, 8, 48⟩,
  ⟨543, 5, 6, 8, 78⟩,
  ⟨543, 8, 8, 8, 48⟩,
  ⟨543, 9, 6, 8, 78⟩,
  ⟨543, 10, 6, 8, 76⟩,
  ⟨543, 16, 8, 6, 48⟩,
  ⟨543, 17, 6, 8, 80⟩,
  ⟨543, 18, 6, 8, 78⟩,
  ⟨543, 20, 6, 8, 78⟩,
  ⟨543, 21, 6, 8, 90⟩,
  ⟨543, 512, 8, 8, 48⟩,
  ⟨543, 513, 6, 8, 78⟩,
  ⟨543, 514, 6, 8, 76⟩,
  ⟨543, 516, 6, 8, 76⟩,
  ⟨543, 517, 6, 8, 88⟩,
  ⟨543, 520, 6, 8, 76⟩,
  ⟨543, 521, 6, 8, 88⟩,
  ⟨543, 522, 6, 8, 86⟩,
  ⟨543, 528, 6, 8, 78⟩,
  ⟨543, 529, 6, 8, 90⟩,
  ⟨543, 530, 6, 8, 88⟩,
  ⟨543, 532, 6, 8, 88⟩,
  ⟨543, 533, 6, 8, 88⟩,
  ⟨544, 32, 8, 8, 16⟩,
  ⟨544, 512, 8, 8, 16⟩,
  ⟨544, 544, 0, 8, 16⟩,
  ⟨545, 1, 8, 8, 24⟩,
  ⟨545, 32, 8, 8, 24⟩,
  ⟨545, 33, 8, 8, 32⟩,
  ⟨545, 512, 8, 8, 24⟩,
  ⟨545, 513, 8, 8, 32⟩,
  ⟨545, 544, 8, 8, 32⟩,
  ⟨545, 545, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range540Keys : erdos1011PriceS10A4L7Range540Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range540Domain 540 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range540Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range540Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range540 {R J : Nat}
    (hR : 540 ≤ R ∧ R < 546) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range540Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range540Keys erdos1011PriceS10A4L7Range540Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range540
