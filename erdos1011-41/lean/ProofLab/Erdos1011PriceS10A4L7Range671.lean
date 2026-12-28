import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range671Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range671Table : List Erdos1011PriceWitness := [
  ⟨671, 1, 6, 4, 42⟩,
  ⟨671, 2, 6, 6, 42⟩,
  ⟨671, 4, 6, 6, 42⟩,
  ⟨671, 5, 4, 6, 72⟩,
  ⟨671, 8, 6, 6, 42⟩,
  ⟨671, 9, 4, 6, 72⟩,
  ⟨671, 10, 4, 6, 72⟩,
  ⟨671, 16, 6, 4, 42⟩,
  ⟨671, 17, 4, 6, 72⟩,
  ⟨671, 18, 4, 6, 72⟩,
  ⟨671, 20, 4, 6, 72⟩,
  ⟨671, 21, 4, 6, 88⟩,
  ⟨671, 128, 6, 6, 42⟩,
  ⟨671, 129, 4, 6, 72⟩,
  ⟨671, 130, 4, 6, 72⟩,
  ⟨671, 132, 4, 6, 72⟩,
  ⟨671, 133, 4, 8, 86⟩,
  ⟨671, 136, 4, 6, 72⟩,
  ⟨671, 137, 4, 8, 86⟩,
  ⟨671, 138, 4, 8, 84⟩,
  ⟨671, 144, 4, 6, 72⟩,
  ⟨671, 145, 4, 6, 88⟩,
  ⟨671, 146, 4, 8, 86⟩,
  ⟨671, 148, 4, 8, 86⟩,
  ⟨671, 149, 4, 8, 92⟩,
  ⟨671, 512, 6, 6, 42⟩,
  ⟨671, 513, 4, 6, 72⟩,
  ⟨671, 514, 4, 6, 72⟩,
  ⟨671, 516, 4, 6, 72⟩,
  ⟨671, 517, 4, 8, 86⟩,
  ⟨671, 520, 4, 6, 72⟩,
  ⟨671, 521, 4, 8, 86⟩,
  ⟨671, 522, 4, 8, 84⟩,
  ⟨671, 528, 4, 6, 72⟩,
  ⟨671, 529, 4, 6, 88⟩,
  ⟨671, 530, 4, 8, 86⟩,
  ⟨671, 532, 4, 8, 86⟩,
  ⟨671, 533, 4, 8, 92⟩,
  ⟨671, 640, 4, 6, 72⟩,
  ⟨671, 641, 4, 8, 86⟩,
  ⟨671, 642, 4, 8, 84⟩,
  ⟨671, 644, 4, 8, 84⟩,
  ⟨671, 645, 4, 8, 90⟩,
  ⟨671, 648, 4, 8, 84⟩,
  ⟨671, 649, 4, 8, 90⟩,
  ⟨671, 650, 4, 8, 88⟩,
  ⟨671, 656, 4, 8, 86⟩,
  ⟨671, 657, 4, 8, 92⟩,
  ⟨671, 658, 4, 8, 90⟩,
  ⟨671, 660, 4, 8, 90⟩,
  ⟨672, 32, 8, 8, 24⟩,
  ⟨672, 128, 8, 8, 24⟩,
  ⟨672, 160, 8, 8, 32⟩,
  ⟨672, 512, 8, 8, 24⟩,
  ⟨672, 544, 8, 8, 32⟩,
  ⟨672, 640, 8, 8, 32⟩,
  ⟨672, 672, 0, 8, 24⟩,
  ⟨673, 1, 8, 6, 32⟩,
  ⟨673, 32, 8, 6, 32⟩,
  ⟨673, 33, 8, 8, 48⟩,
  ⟨673, 128, 8, 8, 32⟩,
  ⟨673, 129, 8, 8, 48⟩,
  ⟨673, 160, 8, 8, 48⟩,
  ⟨673, 161, 8, 8, 48⟩,
  ⟨673, 512, 8, 8, 32⟩,
  ⟨673, 513, 8, 8, 48⟩,
  ⟨673, 544, 8, 8, 48⟩,
  ⟨673, 545, 8, 8, 48⟩,
  ⟨673, 640, 6, 8, 44⟩,
  ⟨673, 641, 6, 8, 44⟩,
  ⟨673, 672, 6, 8, 44⟩,
  ⟨673, 673, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range671Keys : erdos1011PriceS10A4L7Range671Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range671Domain 671 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range671Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range671Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range671 {R J : Nat}
    (hR : 671 ≤ R ∧ R < 674) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range671Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range671Keys erdos1011PriceS10A4L7Range671Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range671
