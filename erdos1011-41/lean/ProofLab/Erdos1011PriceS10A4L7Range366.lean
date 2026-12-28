import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range366Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range366Table : List Erdos1011PriceWitness := [
  ⟨366, 2, 8, 6, 48⟩,
  ⟨366, 4, 8, 8, 48⟩,
  ⟨366, 8, 8, 6, 48⟩,
  ⟨366, 10, 8, 8, 80⟩,
  ⟨366, 32, 8, 6, 48⟩,
  ⟨366, 34, 8, 8, 80⟩,
  ⟨366, 36, 6, 8, 78⟩,
  ⟨366, 40, 8, 8, 80⟩,
  ⟨366, 42, 6, 8, 96⟩,
  ⟨366, 64, 8, 6, 48⟩,
  ⟨366, 66, 8, 8, 80⟩,
  ⟨366, 68, 6, 8, 78⟩,
  ⟨366, 72, 8, 8, 80⟩,
  ⟨366, 74, 6, 8, 96⟩,
  ⟨366, 256, 8, 8, 48⟩,
  ⟨366, 258, 6, 8, 78⟩,
  ⟨366, 260, 6, 8, 72⟩,
  ⟨366, 264, 6, 8, 78⟩,
  ⟨366, 266, 6, 8, 90⟩,
  ⟨366, 288, 6, 8, 78⟩,
  ⟨366, 290, 6, 8, 90⟩,
  ⟨366, 292, 6, 8, 84⟩,
  ⟨366, 296, 6, 8, 90⟩,
  ⟨366, 298, 6, 8, 90⟩,
  ⟨366, 320, 6, 8, 78⟩,
  ⟨366, 322, 6, 8, 90⟩,
  ⟨366, 324, 6, 8, 84⟩,
  ⟨366, 328, 6, 8, 90⟩,
  ⟨366, 330, 6, 8, 90⟩,
  ⟨367, 1, 6, 6, 52⟩,
  ⟨367, 2, 6, 6, 52⟩,
  ⟨367, 4, 6, 6, 52⟩,
  ⟨367, 5, 6, 8, 82⟩,
  ⟨367, 8, 6, 4, 52⟩,
  ⟨367, 9, 6, 6, 84⟩,
  ⟨367, 10, 6, 6, 84⟩,
  ⟨367, 32, 6, 4, 52⟩,
  ⟨367, 33, 6, 6, 84⟩,
  ⟨367, 34, 6, 6, 84⟩,
  ⟨367, 36, 6, 6, 84⟩,
  ⟨367, 37, 6, 8, 102⟩,
  ⟨367, 40, 6, 6, 84⟩,
  ⟨367, 41, 6, 8, 104⟩,
  ⟨367, 42, 6, 8, 104⟩,
  ⟨367, 64, 6, 6, 52⟩,
  ⟨367, 66, 6, 8, 82⟩,
  ⟨367, 68, 6, 8, 82⟩,
  ⟨367, 72, 6, 6, 84⟩,
  ⟨367, 74, 6, 8, 102⟩,
  ⟨367, 256, 6, 6, 52⟩,
  ⟨367, 257, 6, 8, 82⟩,
  ⟨367, 258, 6, 8, 82⟩,
  ⟨367, 260, 6, 8, 82⟩,
  ⟨367, 261, 4, 8, 96⟩,
  ⟨367, 264, 6, 6, 84⟩,
  ⟨367, 265, 6, 8, 102⟩,
  ⟨367, 266, 6, 8, 102⟩,
  ⟨367, 288, 6, 6, 84⟩,
  ⟨367, 289, 6, 8, 102⟩,
  ⟨367, 290, 6, 8, 102⟩,
  ⟨367, 292, 6, 8, 102⟩,
  ⟨367, 293, 4, 8, 102⟩,
  ⟨367, 296, 6, 8, 104⟩,
  ⟨367, 297, 4, 8, 110⟩,
  ⟨367, 298, 4, 8, 110⟩,
  ⟨367, 320, 6, 8, 82⟩,
  ⟨367, 322, 4, 8, 96⟩,
  ⟨367, 324, 4, 8, 96⟩,
  ⟨367, 328, 6, 8, 102⟩,
  ⟨367, 330, 4, 8, 102⟩,
  ⟨368, 16, 8, 8, 32⟩,
  ⟨368, 32, 8, 8, 32⟩,
  ⟨368, 64, 8, 8, 32⟩,
  ⟨368, 80, 8, 8, 48⟩,
  ⟨368, 256, 8, 8, 32⟩,
  ⟨368, 272, 8, 8, 48⟩,
  ⟨368, 288, 8, 8, 48⟩,
  ⟨368, 320, 8, 8, 48⟩,
  ⟨368, 336, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range366Keys : erdos1011PriceS10A4L7Range366Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range366Domain 366 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range366Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range366Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range366 {R J : Nat}
    (hR : 366 ≤ R ∧ R < 369) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range366Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range366Keys erdos1011PriceS10A4L7Range366Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range366
