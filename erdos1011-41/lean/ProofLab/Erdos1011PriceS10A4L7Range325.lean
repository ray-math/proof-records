import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range325Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range325Table : List Erdos1011PriceWitness := [
  ⟨325, 1, 8, 8, 32⟩,
  ⟨325, 4, 8, 8, 32⟩,
  ⟨325, 5, 8, 8, 48⟩,
  ⟨325, 64, 8, 8, 32⟩,
  ⟨325, 68, 8, 8, 48⟩,
  ⟨325, 256, 8, 8, 32⟩,
  ⟨325, 257, 8, 8, 48⟩,
  ⟨325, 260, 8, 8, 48⟩,
  ⟨325, 261, 8, 8, 48⟩,
  ⟨325, 320, 8, 8, 48⟩,
  ⟨325, 324, 8, 8, 48⟩,
  ⟨326, 2, 8, 8, 32⟩,
  ⟨326, 4, 8, 8, 32⟩,
  ⟨326, 64, 8, 8, 32⟩,
  ⟨326, 66, 8, 8, 48⟩,
  ⟨326, 68, 8, 8, 48⟩,
  ⟨326, 256, 8, 8, 32⟩,
  ⟨326, 258, 8, 8, 48⟩,
  ⟨326, 260, 8, 8, 48⟩,
  ⟨326, 320, 8, 8, 48⟩,
  ⟨326, 322, 8, 8, 48⟩,
  ⟨326, 324, 8, 8, 48⟩,
  ⟨327, 1, 8, 8, 40⟩,
  ⟨327, 2, 8, 8, 40⟩,
  ⟨327, 4, 8, 8, 40⟩,
  ⟨327, 5, 8, 8, 64⟩,
  ⟨327, 64, 8, 8, 40⟩,
  ⟨327, 66, 8, 8, 64⟩,
  ⟨327, 68, 8, 8, 64⟩,
  ⟨327, 256, 8, 8, 40⟩,
  ⟨327, 257, 8, 8, 64⟩,
  ⟨327, 258, 8, 8, 64⟩,
  ⟨327, 260, 8, 8, 64⟩,
  ⟨327, 261, 8, 8, 72⟩,
  ⟨327, 320, 8, 8, 64⟩,
  ⟨327, 322, 8, 8, 72⟩,
  ⟨327, 324, 8, 8, 72⟩,
  ⟨328, 8, 8, 8, 24⟩,
  ⟨328, 64, 8, 8, 24⟩,
  ⟨328, 72, 8, 8, 32⟩,
  ⟨328, 256, 8, 8, 24⟩,
  ⟨328, 264, 8, 8, 32⟩,
  ⟨328, 320, 8, 8, 32⟩,
  ⟨328, 328, 0, 8, 24⟩,
  ⟨329, 1, 8, 8, 32⟩,
  ⟨329, 8, 8, 8, 32⟩,
  ⟨329, 9, 8, 8, 48⟩,
  ⟨329, 64, 8, 8, 32⟩,
  ⟨329, 72, 8, 8, 48⟩,
  ⟨329, 256, 8, 8, 32⟩,
  ⟨329, 257, 8, 8, 48⟩,
  ⟨329, 264, 8, 8, 48⟩,
  ⟨329, 265, 8, 8, 48⟩,
  ⟨329, 320, 8, 8, 48⟩,
  ⟨329, 328, 8, 8, 48⟩,
  ⟨330, 2, 8, 8, 32⟩,
  ⟨330, 8, 8, 8, 32⟩,
  ⟨330, 10, 8, 8, 48⟩,
  ⟨330, 64, 8, 8, 32⟩,
  ⟨330, 66, 8, 8, 48⟩,
  ⟨330, 72, 8, 8, 48⟩,
  ⟨330, 74, 8, 8, 48⟩,
  ⟨330, 256, 8, 8, 32⟩,
  ⟨330, 258, 8, 8, 48⟩,
  ⟨330, 264, 8, 8, 48⟩,
  ⟨330, 266, 8, 8, 48⟩,
  ⟨330, 320, 8, 8, 48⟩,
  ⟨330, 322, 8, 8, 48⟩,
  ⟨330, 328, 6, 8, 46⟩,
  ⟨330, 330, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range325Keys : erdos1011PriceS10A4L7Range325Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range325Domain 325 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range325Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range325Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range325 {R J : Nat}
    (hR : 325 ≤ R ∧ R < 331) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range325Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range325Keys erdos1011PriceS10A4L7Range325Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range325
