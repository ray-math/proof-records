import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range321Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range321Table : List Erdos1011PriceWitness := [
  ⟨321, 1, 8, 8, 24⟩,
  ⟨321, 64, 8, 8, 24⟩,
  ⟨321, 65, 8, 8, 32⟩,
  ⟨321, 256, 8, 8, 24⟩,
  ⟨321, 257, 8, 8, 32⟩,
  ⟨321, 320, 8, 8, 32⟩,
  ⟨321, 321, 0, 8, 24⟩,
  ⟨322, 2, 8, 8, 24⟩,
  ⟨322, 64, 8, 8, 24⟩,
  ⟨322, 66, 8, 8, 32⟩,
  ⟨322, 256, 8, 8, 24⟩,
  ⟨322, 258, 8, 8, 32⟩,
  ⟨322, 320, 8, 8, 32⟩,
  ⟨322, 322, 0, 8, 24⟩,
  ⟨323, 1, 8, 8, 32⟩,
  ⟨323, 2, 8, 8, 32⟩,
  ⟨323, 64, 8, 8, 32⟩,
  ⟨323, 65, 8, 8, 48⟩,
  ⟨323, 66, 8, 8, 48⟩,
  ⟨323, 256, 8, 8, 32⟩,
  ⟨323, 257, 8, 8, 48⟩,
  ⟨323, 258, 8, 8, 48⟩,
  ⟨323, 320, 8, 8, 48⟩,
  ⟨323, 321, 8, 8, 48⟩,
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
  ⟨325, 257, 8, 8, 48⟩,
  ⟨325, 260, 8, 8, 48⟩,
  ⟨325, 261, 8, 8, 48⟩,
  ⟨325, 320, 8, 8, 48⟩,
  ⟨325, 321, 8, 8, 48⟩,
  ⟨325, 324, 8, 8, 48⟩,
  ⟨325, 325, 0, 8, 32⟩,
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
  ⟨327, 65, 8, 8, 64⟩,
  ⟨327, 66, 8, 8, 64⟩,
  ⟨327, 68, 8, 8, 64⟩,
  ⟨327, 69, 8, 8, 72⟩,
  ⟨327, 256, 8, 8, 40⟩,
  ⟨327, 257, 8, 8, 64⟩,
  ⟨327, 258, 8, 8, 64⟩,
  ⟨327, 260, 8, 8, 64⟩,
  ⟨327, 261, 8, 8, 72⟩,
  ⟨327, 320, 8, 8, 64⟩,
  ⟨327, 321, 8, 8, 72⟩,
  ⟨327, 322, 8, 8, 72⟩,
  ⟨327, 324, 8, 8, 72⟩,
  ⟨327, 325, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range321Keys : erdos1011PriceS10A4L5Range321Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range321Domain 321 7 := by decide +kernel

theorem erdos1011PriceS10A4L5Range321Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range321Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range321 {R J : Nat}
    (hR : 321 ≤ R ∧ R < 328) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range321Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range321Keys erdos1011PriceS10A4L5Range321Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range321
