import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range319Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range319Table : List Erdos1011PriceWitness := [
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
  ⟨319, 266, 3, 8, 76⟩,
  ⟨319, 272, 4, 6, 60⟩,
  ⟨319, 273, 4, 6, 76⟩,
  ⟨319, 274, 3, 8, 74⟩,
  ⟨319, 276, 3, 8, 76⟩,
  ⟨319, 277, 3, 8, 85⟩,
  ⟨319, 288, 4, 4, 60⟩,
  ⟨319, 289, 4, 6, 76⟩,
  ⟨319, 290, 4, 6, 76⟩,
  ⟨319, 292, 4, 6, 76⟩,
  ⟨319, 293, 4, 8, 88⟩,
  ⟨319, 296, 4, 6, 76⟩,
  ⟨319, 297, 4, 8, 88⟩,
  ⟨319, 298, 3, 8, 85⟩,
  ⟨320, 64, 10, 8, 18⟩,
  ⟨320, 256, 8, 10, 18⟩,
  ⟨320, 320, 0, 10, 20⟩,
  ⟨321, 1, 8, 8, 26⟩,
  ⟨321, 64, 8, 8, 26⟩,
  ⟨321, 256, 8, 8, 26⟩,
  ⟨321, 257, 8, 10, 36⟩,
  ⟨321, 320, 8, 10, 36⟩,
  ⟨322, 2, 10, 6, 28⟩,
  ⟨322, 64, 10, 6, 28⟩,
  ⟨322, 66, 10, 8, 36⟩,
  ⟨322, 256, 6, 10, 26⟩,
  ⟨322, 258, 6, 10, 34⟩,
  ⟨322, 320, 6, 10, 34⟩,
  ⟨322, 322, 0, 10, 30⟩,
  ⟨323, 1, 8, 8, 32⟩,
  ⟨323, 2, 8, 6, 32⟩,
  ⟨323, 64, 8, 6, 32⟩,
  ⟨323, 66, 8, 8, 48⟩,
  ⟨323, 256, 8, 8, 32⟩,
  ⟨323, 257, 6, 10, 48⟩,
  ⟨323, 258, 6, 8, 50⟩,
  ⟨323, 320, 6, 8, 50⟩,
  ⟨323, 322, 6, 10, 54⟩,
  ⟨324, 4, 8, 8, 28⟩,
  ⟨324, 64, 8, 8, 28⟩,
  ⟨324, 68, 8, 8, 36⟩,
  ⟨324, 256, 8, 10, 26⟩,
  ⟨324, 260, 6, 10, 36⟩,
  ⟨324, 320, 6, 10, 36⟩,
  ⟨324, 324, 0, 10, 30⟩]

theorem erdos1011PriceS9A5L7Range319Keys : erdos1011PriceS9A5L7Range319Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range319Domain 319 6 := by decide +kernel

theorem erdos1011PriceS9A5L7Range319Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range319Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range319 {R J : Nat}
    (hR : 319 ≤ R ∧ R < 325) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range319Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range319Keys erdos1011PriceS9A5L7Range319Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range319
