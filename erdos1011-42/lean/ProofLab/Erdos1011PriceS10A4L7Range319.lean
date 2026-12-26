import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range319Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range319Table : List Erdos1011PriceWitness := [
  ⟨319, 1, 6, 4, 52⟩,
  ⟨319, 2, 6, 6, 52⟩,
  ⟨319, 4, 6, 6, 52⟩,
  ⟨319, 5, 6, 6, 84⟩,
  ⟨319, 8, 6, 6, 52⟩,
  ⟨319, 9, 6, 6, 84⟩,
  ⟨319, 10, 6, 8, 82⟩,
  ⟨319, 16, 6, 6, 52⟩,
  ⟨319, 17, 6, 6, 84⟩,
  ⟨319, 18, 6, 8, 82⟩,
  ⟨319, 20, 6, 8, 82⟩,
  ⟨319, 21, 6, 8, 102⟩,
  ⟨319, 32, 6, 4, 52⟩,
  ⟨319, 33, 6, 6, 84⟩,
  ⟨319, 34, 6, 6, 84⟩,
  ⟨319, 36, 6, 6, 84⟩,
  ⟨319, 37, 6, 8, 104⟩,
  ⟨319, 40, 6, 6, 84⟩,
  ⟨319, 41, 6, 8, 104⟩,
  ⟨319, 42, 6, 8, 102⟩,
  ⟨319, 256, 6, 6, 52⟩,
  ⟨319, 257, 6, 6, 84⟩,
  ⟨319, 258, 6, 8, 82⟩,
  ⟨319, 260, 6, 8, 82⟩,
  ⟨319, 261, 6, 8, 102⟩,
  ⟨319, 264, 6, 8, 82⟩,
  ⟨319, 265, 6, 8, 102⟩,
  ⟨319, 266, 4, 8, 96⟩,
  ⟨319, 272, 6, 8, 82⟩,
  ⟨319, 273, 6, 8, 102⟩,
  ⟨319, 274, 4, 8, 96⟩,
  ⟨319, 276, 4, 8, 96⟩,
  ⟨319, 277, 4, 8, 102⟩,
  ⟨319, 288, 6, 6, 84⟩,
  ⟨319, 289, 6, 8, 104⟩,
  ⟨319, 290, 6, 8, 102⟩,
  ⟨319, 292, 6, 8, 102⟩,
  ⟨319, 293, 4, 8, 110⟩,
  ⟨319, 296, 6, 8, 102⟩,
  ⟨319, 297, 4, 8, 110⟩,
  ⟨319, 298, 4, 8, 102⟩,
  ⟨320, 64, 8, 8, 16⟩,
  ⟨320, 256, 8, 8, 16⟩,
  ⟨320, 320, 0, 8, 16⟩,
  ⟨321, 1, 8, 8, 24⟩,
  ⟨321, 64, 8, 8, 24⟩,
  ⟨321, 256, 8, 8, 24⟩,
  ⟨321, 257, 8, 8, 32⟩,
  ⟨321, 320, 8, 8, 32⟩,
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
  ⟨323, 66, 8, 8, 48⟩,
  ⟨323, 256, 8, 8, 32⟩,
  ⟨323, 257, 8, 8, 48⟩,
  ⟨323, 258, 8, 8, 48⟩,
  ⟨323, 320, 8, 8, 48⟩,
  ⟨323, 322, 8, 8, 48⟩,
  ⟨324, 4, 8, 8, 24⟩,
  ⟨324, 64, 8, 8, 24⟩,
  ⟨324, 68, 8, 8, 32⟩,
  ⟨324, 256, 8, 8, 24⟩,
  ⟨324, 260, 8, 8, 32⟩,
  ⟨324, 320, 8, 8, 32⟩,
  ⟨324, 324, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range319Keys : erdos1011PriceS10A4L7Range319Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range319Domain 319 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range319Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range319Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range319 {R J : Nat}
    (hR : 319 ≤ R ∧ R < 325) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range319Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range319Keys erdos1011PriceS10A4L7Range319Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range319
