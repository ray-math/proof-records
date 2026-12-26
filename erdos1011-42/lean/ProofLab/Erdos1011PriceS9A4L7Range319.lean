import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range319Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range319Table : List Erdos1011PriceWitness := [
  ⟨319, 1, 4, 2, 38⟩,
  ⟨319, 2, 4, 4, 38⟩,
  ⟨319, 4, 4, 4, 38⟩,
  ⟨319, 5, 4, 4, 60⟩,
  ⟨319, 8, 4, 4, 38⟩,
  ⟨319, 9, 4, 4, 60⟩,
  ⟨319, 10, 4, 6, 60⟩,
  ⟨319, 16, 4, 4, 38⟩,
  ⟨319, 17, 4, 4, 60⟩,
  ⟨319, 18, 4, 6, 60⟩,
  ⟨319, 20, 4, 6, 60⟩,
  ⟨319, 21, 4, 6, 76⟩,
  ⟨319, 32, 4, 2, 38⟩,
  ⟨319, 33, 4, 4, 60⟩,
  ⟨319, 34, 4, 4, 60⟩,
  ⟨319, 36, 4, 4, 60⟩,
  ⟨319, 37, 4, 6, 76⟩,
  ⟨319, 40, 4, 4, 60⟩,
  ⟨319, 41, 4, 6, 76⟩,
  ⟨319, 42, 4, 6, 76⟩,
  ⟨319, 256, 4, 4, 38⟩,
  ⟨319, 257, 4, 4, 60⟩,
  ⟨319, 258, 4, 6, 60⟩,
  ⟨319, 260, 4, 6, 60⟩,
  ⟨319, 261, 4, 6, 76⟩,
  ⟨319, 264, 4, 6, 60⟩,
  ⟨319, 265, 4, 6, 76⟩,
  ⟨319, 266, 3, 8, 74⟩,
  ⟨319, 272, 4, 6, 60⟩,
  ⟨319, 273, 3, 6, 76⟩,
  ⟨319, 274, 3, 8, 72⟩,
  ⟨319, 276, 3, 8, 74⟩,
  ⟨319, 277, 3, 8, 81⟩,
  ⟨319, 288, 4, 4, 60⟩,
  ⟨319, 289, 4, 6, 76⟩,
  ⟨319, 290, 3, 6, 76⟩,
  ⟨319, 292, 4, 6, 76⟩,
  ⟨319, 293, 4, 8, 86⟩,
  ⟨319, 296, 4, 6, 76⟩,
  ⟨319, 297, 4, 8, 86⟩,
  ⟨319, 298, 3, 8, 81⟩,
  ⟨320, 64, 8, 8, 16⟩,
  ⟨320, 256, 8, 8, 16⟩,
  ⟨320, 320, 0, 8, 16⟩,
  ⟨321, 1, 8, 8, 24⟩,
  ⟨321, 64, 8, 8, 24⟩,
  ⟨321, 256, 8, 8, 24⟩,
  ⟨321, 257, 8, 8, 32⟩,
  ⟨321, 320, 8, 8, 32⟩,
  ⟨322, 2, 8, 6, 24⟩,
  ⟨322, 64, 8, 6, 24⟩,
  ⟨322, 66, 8, 8, 32⟩,
  ⟨322, 256, 6, 8, 24⟩,
  ⟨322, 258, 6, 8, 30⟩,
  ⟨322, 320, 6, 8, 30⟩,
  ⟨322, 322, 0, 8, 24⟩,
  ⟨323, 1, 8, 8, 32⟩,
  ⟨323, 2, 8, 6, 32⟩,
  ⟨323, 64, 8, 6, 32⟩,
  ⟨323, 66, 8, 8, 48⟩,
  ⟨323, 256, 8, 8, 32⟩,
  ⟨323, 257, 6, 8, 44⟩,
  ⟨323, 258, 6, 8, 48⟩,
  ⟨323, 320, 6, 8, 48⟩,
  ⟨323, 322, 6, 8, 48⟩,
  ⟨324, 4, 8, 8, 24⟩,
  ⟨324, 64, 8, 8, 24⟩,
  ⟨324, 68, 8, 8, 32⟩,
  ⟨324, 256, 8, 8, 24⟩,
  ⟨324, 260, 6, 8, 32⟩,
  ⟨324, 320, 6, 8, 32⟩,
  ⟨324, 324, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L7Range319Keys : erdos1011PriceS9A4L7Range319Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range319Domain 319 6 := by decide +kernel

theorem erdos1011PriceS9A4L7Range319Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range319Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range319 {R J : Nat}
    (hR : 319 ≤ R ∧ R < 325) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range319Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range319Keys erdos1011PriceS9A4L7Range319Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range319
