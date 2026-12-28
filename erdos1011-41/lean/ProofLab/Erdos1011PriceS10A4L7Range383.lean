import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range383Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range383Table : List Erdos1011PriceWitness := [
  ⟨383, 1, 4, 4, 48⟩,
  ⟨383, 2, 4, 4, 48⟩,
  ⟨383, 4, 4, 4, 48⟩,
  ⟨383, 5, 4, 6, 74⟩,
  ⟨383, 8, 4, 4, 48⟩,
  ⟨383, 9, 4, 6, 74⟩,
  ⟨383, 10, 4, 6, 74⟩,
  ⟨383, 16, 4, 4, 48⟩,
  ⟨383, 17, 4, 6, 74⟩,
  ⟨383, 18, 4, 6, 74⟩,
  ⟨383, 20, 4, 6, 74⟩,
  ⟨383, 21, 4, 8, 94⟩,
  ⟨383, 32, 4, 4, 48⟩,
  ⟨383, 33, 4, 6, 74⟩,
  ⟨383, 34, 4, 6, 74⟩,
  ⟨383, 36, 4, 6, 74⟩,
  ⟨383, 37, 4, 8, 94⟩,
  ⟨383, 40, 4, 6, 74⟩,
  ⟨383, 41, 4, 8, 94⟩,
  ⟨383, 42, 4, 8, 94⟩,
  ⟨383, 64, 4, 4, 48⟩,
  ⟨383, 66, 4, 6, 74⟩,
  ⟨383, 68, 4, 6, 74⟩,
  ⟨383, 72, 4, 6, 74⟩,
  ⟨383, 74, 4, 8, 94⟩,
  ⟨383, 80, 4, 6, 74⟩,
  ⟨383, 82, 4, 8, 94⟩,
  ⟨383, 84, 4, 8, 94⟩,
  ⟨383, 256, 4, 4, 48⟩,
  ⟨383, 257, 4, 6, 74⟩,
  ⟨383, 258, 4, 6, 74⟩,
  ⟨383, 260, 4, 6, 74⟩,
  ⟨383, 261, 4, 8, 94⟩,
  ⟨383, 264, 4, 6, 74⟩,
  ⟨383, 265, 4, 8, 94⟩,
  ⟨383, 266, 4, 8, 94⟩,
  ⟨383, 272, 4, 6, 74⟩,
  ⟨383, 273, 4, 8, 94⟩,
  ⟨383, 274, 4, 8, 94⟩,
  ⟨383, 276, 4, 8, 94⟩,
  ⟨383, 277, 4, 8, 104⟩,
  ⟨383, 288, 4, 6, 74⟩,
  ⟨383, 289, 4, 8, 94⟩,
  ⟨383, 290, 4, 8, 94⟩,
  ⟨383, 292, 4, 8, 94⟩,
  ⟨383, 293, 4, 8, 104⟩,
  ⟨383, 296, 4, 8, 94⟩,
  ⟨383, 297, 4, 8, 104⟩,
  ⟨383, 298, 4, 8, 104⟩,
  ⟨383, 320, 4, 6, 74⟩,
  ⟨383, 322, 4, 8, 94⟩,
  ⟨383, 324, 4, 8, 94⟩,
  ⟨383, 328, 4, 8, 94⟩,
  ⟨383, 330, 4, 8, 104⟩,
  ⟨383, 336, 4, 8, 94⟩,
  ⟨383, 338, 4, 8, 104⟩,
  ⟨383, 340, 4, 8, 104⟩,
  ⟨384, 128, 8, 8, 16⟩,
  ⟨384, 256, 8, 8, 16⟩,
  ⟨384, 384, 0, 8, 16⟩,
  ⟨385, 1, 8, 8, 24⟩,
  ⟨385, 128, 8, 8, 24⟩,
  ⟨385, 129, 8, 8, 32⟩,
  ⟨385, 256, 8, 8, 24⟩,
  ⟨385, 257, 8, 8, 32⟩,
  ⟨385, 384, 8, 8, 32⟩,
  ⟨385, 385, 0, 8, 24⟩,
  ⟨386, 2, 8, 8, 24⟩,
  ⟨386, 128, 8, 8, 24⟩,
  ⟨386, 130, 8, 8, 32⟩,
  ⟨386, 256, 8, 8, 24⟩,
  ⟨386, 258, 8, 8, 32⟩,
  ⟨386, 384, 8, 8, 32⟩,
  ⟨386, 386, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range383Keys : erdos1011PriceS10A4L7Range383Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range383Domain 383 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range383Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range383Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range383 {R J : Nat}
    (hR : 383 ≤ R ∧ R < 387) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range383Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range383Keys erdos1011PriceS10A4L7Range383Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range383
