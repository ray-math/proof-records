import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range802Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range802Table : List Erdos1011PriceWitness := [
  ⟨802, 2, 8, 8, 32⟩,
  ⟨802, 32, 8, 8, 32⟩,
  ⟨802, 34, 8, 8, 48⟩,
  ⟨802, 256, 8, 8, 32⟩,
  ⟨802, 258, 8, 8, 48⟩,
  ⟨802, 288, 8, 8, 48⟩,
  ⟨802, 290, 8, 8, 48⟩,
  ⟨802, 512, 8, 8, 32⟩,
  ⟨802, 514, 8, 8, 48⟩,
  ⟨802, 544, 8, 8, 48⟩,
  ⟨802, 546, 8, 8, 48⟩,
  ⟨802, 768, 6, 8, 48⟩,
  ⟨802, 770, 6, 8, 46⟩,
  ⟨802, 800, 6, 8, 46⟩,
  ⟨802, 802, 0, 8, 32⟩,
  ⟨803, 1, 8, 6, 40⟩,
  ⟨803, 2, 8, 8, 40⟩,
  ⟨803, 32, 8, 6, 38⟩,
  ⟨803, 33, 8, 8, 64⟩,
  ⟨803, 34, 8, 8, 64⟩,
  ⟨803, 256, 8, 8, 40⟩,
  ⟨803, 257, 8, 8, 64⟩,
  ⟨803, 258, 6, 8, 64⟩,
  ⟨803, 288, 8, 8, 64⟩,
  ⟨803, 289, 8, 8, 72⟩,
  ⟨803, 290, 6, 8, 72⟩,
  ⟨803, 512, 8, 8, 40⟩,
  ⟨803, 513, 8, 8, 64⟩,
  ⟨803, 514, 6, 8, 64⟩,
  ⟨803, 544, 8, 8, 64⟩,
  ⟨803, 545, 8, 8, 72⟩,
  ⟨803, 546, 6, 8, 72⟩,
  ⟨803, 768, 6, 8, 58⟩,
  ⟨803, 769, 6, 8, 64⟩,
  ⟨803, 770, 6, 8, 62⟩,
  ⟨803, 800, 6, 8, 66⟩,
  ⟨803, 801, 6, 8, 60⟩,
  ⟨803, 802, 6, 8, 58⟩,
  ⟨804, 4, 8, 8, 32⟩,
  ⟨804, 32, 8, 8, 32⟩,
  ⟨804, 36, 8, 8, 48⟩,
  ⟨804, 256, 8, 8, 32⟩,
  ⟨804, 260, 8, 8, 48⟩,
  ⟨804, 288, 8, 8, 48⟩,
  ⟨804, 292, 8, 8, 48⟩,
  ⟨804, 512, 8, 8, 32⟩,
  ⟨804, 516, 8, 8, 48⟩,
  ⟨804, 544, 8, 8, 48⟩,
  ⟨804, 548, 8, 8, 48⟩,
  ⟨804, 768, 6, 8, 48⟩,
  ⟨804, 772, 6, 8, 46⟩,
  ⟨804, 800, 6, 8, 46⟩,
  ⟨804, 804, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range802Keys : erdos1011PriceS10A4L7Range802Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range802Domain 802 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range802Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range802Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range802 {R J : Nat}
    (hR : 802 ≤ R ∧ R < 805) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range802Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range802Keys erdos1011PriceS10A4L7Range802Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range802
