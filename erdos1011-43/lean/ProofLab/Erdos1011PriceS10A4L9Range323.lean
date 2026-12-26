import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range323Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range323Table : List Erdos1011PriceWitness := [
  ⟨323, 1, 8, 8, 32⟩,
  ⟨323, 2, 8, 8, 32⟩,
  ⟨323, 64, 8, 6, 32⟩,
  ⟨323, 65, 8, 8, 48⟩,
  ⟨323, 66, 8, 8, 48⟩,
  ⟨323, 256, 8, 8, 32⟩,
  ⟨323, 258, 8, 8, 48⟩,
  ⟨323, 320, 8, 8, 48⟩,
  ⟨323, 322, 8, 8, 48⟩,
  ⟨324, 4, 8, 8, 24⟩,
  ⟨324, 64, 8, 8, 24⟩,
  ⟨324, 68, 8, 8, 32⟩,
  ⟨324, 256, 8, 8, 24⟩,
  ⟨324, 260, 8, 8, 32⟩,
  ⟨324, 320, 8, 8, 32⟩,
  ⟨324, 324, 0, 8, 24⟩,
  ⟨325, 1, 8, 8, 32⟩,
  ⟨325, 4, 8, 8, 32⟩,
  ⟨325, 5, 8, 8, 48⟩,
  ⟨325, 64, 8, 8, 32⟩,
  ⟨325, 65, 8, 8, 48⟩,
  ⟨325, 68, 8, 8, 48⟩,
  ⟨325, 69, 8, 8, 48⟩,
  ⟨325, 256, 8, 8, 32⟩,
  ⟨325, 260, 8, 8, 48⟩,
  ⟨325, 320, 8, 8, 48⟩,
  ⟨325, 324, 8, 8, 48⟩,
  ⟨326, 2, 8, 8, 32⟩,
  ⟨326, 4, 8, 8, 32⟩,
  ⟨326, 64, 8, 8, 32⟩,
  ⟨326, 66, 8, 8, 48⟩,
  ⟨326, 68, 8, 8, 48⟩,
  ⟨326, 256, 8, 6, 32⟩,
  ⟨326, 258, 8, 8, 48⟩,
  ⟨326, 260, 8, 8, 48⟩,
  ⟨326, 320, 8, 8, 48⟩,
  ⟨326, 322, 8, 8, 48⟩,
  ⟨326, 324, 8, 8, 48⟩,
  ⟨327, 1, 8, 8, 40⟩,
  ⟨327, 2, 8, 8, 40⟩,
  ⟨327, 4, 8, 8, 40⟩,
  ⟨327, 5, 6, 8, 64⟩,
  ⟨327, 64, 8, 6, 38⟩,
  ⟨327, 65, 8, 8, 64⟩,
  ⟨327, 66, 8, 8, 64⟩,
  ⟨327, 68, 8, 8, 64⟩,
  ⟨327, 69, 6, 8, 72⟩,
  ⟨327, 256, 8, 6, 40⟩,
  ⟨327, 258, 8, 8, 64⟩,
  ⟨327, 260, 8, 8, 64⟩,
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
  ⟨329, 65, 8, 8, 48⟩,
  ⟨329, 72, 8, 8, 48⟩,
  ⟨329, 73, 8, 8, 48⟩,
  ⟨329, 256, 8, 8, 32⟩,
  ⟨329, 264, 8, 8, 48⟩,
  ⟨329, 320, 8, 8, 48⟩,
  ⟨329, 328, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range323Keys : erdos1011PriceS10A4L9Range323Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range323Domain 323 7 := by decide +kernel

theorem erdos1011PriceS10A4L9Range323Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range323Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range323 {R J : Nat}
    (hR : 323 ≤ R ∧ R < 330) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range323Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range323Keys erdos1011PriceS10A4L9Range323Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range323
