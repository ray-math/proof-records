import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range383Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range383Table : List Erdos1011PriceWitness := [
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
  ⟨383, 21, 4, 8, 96⟩,
  ⟨383, 32, 4, 4, 48⟩,
  ⟨383, 33, 4, 6, 74⟩,
  ⟨383, 34, 4, 6, 74⟩,
  ⟨383, 36, 4, 6, 74⟩,
  ⟨383, 37, 4, 8, 96⟩,
  ⟨383, 40, 4, 6, 74⟩,
  ⟨383, 41, 4, 8, 96⟩,
  ⟨383, 42, 4, 8, 96⟩,
  ⟨383, 64, 4, 4, 48⟩,
  ⟨383, 66, 4, 6, 74⟩,
  ⟨383, 68, 4, 6, 74⟩,
  ⟨383, 72, 4, 6, 74⟩,
  ⟨383, 74, 4, 8, 96⟩,
  ⟨383, 80, 4, 6, 74⟩,
  ⟨383, 82, 4, 8, 96⟩,
  ⟨383, 84, 4, 8, 96⟩,
  ⟨383, 256, 4, 4, 48⟩,
  ⟨383, 257, 4, 6, 74⟩,
  ⟨383, 258, 4, 6, 74⟩,
  ⟨383, 260, 4, 6, 74⟩,
  ⟨383, 261, 4, 8, 96⟩,
  ⟨383, 264, 4, 6, 74⟩,
  ⟨383, 265, 4, 8, 96⟩,
  ⟨383, 266, 4, 8, 96⟩,
  ⟨383, 272, 4, 6, 74⟩,
  ⟨383, 273, 4, 8, 96⟩,
  ⟨383, 274, 4, 8, 96⟩,
  ⟨383, 276, 4, 8, 96⟩,
  ⟨383, 277, 4, 10, 112⟩,
  ⟨383, 288, 4, 6, 74⟩,
  ⟨383, 289, 4, 8, 96⟩,
  ⟨383, 290, 4, 8, 96⟩,
  ⟨383, 292, 4, 8, 96⟩,
  ⟨383, 293, 4, 10, 112⟩,
  ⟨383, 296, 4, 8, 96⟩,
  ⟨383, 297, 4, 10, 112⟩,
  ⟨383, 298, 4, 10, 112⟩,
  ⟨383, 320, 4, 6, 74⟩,
  ⟨383, 322, 4, 8, 96⟩,
  ⟨383, 324, 4, 8, 96⟩,
  ⟨383, 328, 4, 8, 96⟩,
  ⟨383, 330, 4, 10, 112⟩,
  ⟨383, 336, 4, 8, 96⟩,
  ⟨383, 338, 4, 10, 112⟩,
  ⟨383, 340, 4, 10, 112⟩,
  ⟨384, 128, 10, 10, 20⟩,
  ⟨384, 256, 10, 10, 20⟩,
  ⟨384, 384, 0, 10, 20⟩,
  ⟨385, 1, 10, 8, 28⟩,
  ⟨385, 128, 10, 10, 30⟩,
  ⟨385, 129, 10, 10, 40⟩,
  ⟨385, 256, 10, 10, 30⟩,
  ⟨385, 257, 10, 10, 40⟩,
  ⟨385, 384, 8, 10, 36⟩,
  ⟨385, 385, 0, 10, 30⟩,
  ⟨386, 2, 10, 8, 28⟩,
  ⟨386, 128, 10, 10, 30⟩,
  ⟨386, 130, 10, 10, 40⟩,
  ⟨386, 256, 10, 10, 30⟩,
  ⟨386, 258, 10, 10, 40⟩,
  ⟨386, 384, 8, 10, 36⟩,
  ⟨386, 386, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L7Range383Keys : erdos1011PriceS10A5L7Range383Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range383Domain 383 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range383Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range383Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range383 {R J : Nat}
    (hR : 383 ≤ R ∧ R < 387) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range383Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range383Keys erdos1011PriceS10A5L7Range383Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range383
