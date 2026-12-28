import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range383Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range383Table : List Erdos1011PriceWitness := [
  ⟨383, 1, 4, 4, 44⟩,
  ⟨383, 2, 4, 4, 44⟩,
  ⟨383, 4, 4, 4, 44⟩,
  ⟨383, 5, 4, 6, 70⟩,
  ⟨383, 8, 4, 4, 44⟩,
  ⟨383, 9, 4, 6, 70⟩,
  ⟨383, 10, 4, 6, 70⟩,
  ⟨383, 16, 4, 4, 44⟩,
  ⟨383, 17, 4, 6, 70⟩,
  ⟨383, 18, 4, 6, 70⟩,
  ⟨383, 20, 4, 6, 70⟩,
  ⟨383, 21, 4, 8, 92⟩,
  ⟨383, 32, 4, 4, 44⟩,
  ⟨383, 33, 4, 6, 70⟩,
  ⟨383, 34, 4, 6, 70⟩,
  ⟨383, 36, 4, 6, 70⟩,
  ⟨383, 37, 3, 8, 92⟩,
  ⟨383, 40, 4, 6, 70⟩,
  ⟨383, 41, 3, 8, 92⟩,
  ⟨383, 42, 4, 8, 92⟩,
  ⟨383, 64, 4, 2, 44⟩,
  ⟨383, 65, 4, 4, 70⟩,
  ⟨383, 66, 4, 4, 70⟩,
  ⟨383, 68, 4, 4, 70⟩,
  ⟨383, 69, 4, 6, 90⟩,
  ⟨383, 72, 4, 4, 70⟩,
  ⟨383, 73, 4, 6, 90⟩,
  ⟨383, 74, 4, 6, 90⟩,
  ⟨383, 80, 4, 4, 70⟩,
  ⟨383, 81, 4, 6, 90⟩,
  ⟨383, 82, 4, 6, 90⟩,
  ⟨383, 84, 4, 6, 90⟩,
  ⟨383, 85, 4, 8, 106⟩,
  ⟨383, 256, 4, 2, 44⟩,
  ⟨383, 258, 4, 4, 70⟩,
  ⟨383, 260, 4, 4, 70⟩,
  ⟨383, 264, 4, 4, 70⟩,
  ⟨383, 266, 4, 6, 90⟩,
  ⟨383, 272, 4, 4, 70⟩,
  ⟨383, 274, 4, 6, 90⟩,
  ⟨383, 276, 4, 6, 90⟩,
  ⟨383, 288, 4, 4, 70⟩,
  ⟨383, 290, 4, 6, 90⟩,
  ⟨383, 292, 4, 6, 90⟩,
  ⟨383, 296, 4, 6, 90⟩,
  ⟨383, 298, 4, 8, 106⟩,
  ⟨383, 320, 4, 4, 70⟩,
  ⟨383, 322, 4, 6, 90⟩,
  ⟨383, 324, 4, 6, 90⟩,
  ⟨383, 328, 4, 6, 90⟩,
  ⟨383, 330, 4, 8, 106⟩,
  ⟨383, 336, 4, 6, 90⟩,
  ⟨383, 338, 4, 8, 106⟩,
  ⟨383, 340, 4, 8, 106⟩,
  ⟨384, 128, 10, 10, 20⟩,
  ⟨384, 256, 10, 10, 20⟩,
  ⟨385, 1, 10, 8, 30⟩,
  ⟨385, 128, 10, 8, 30⟩,
  ⟨385, 129, 10, 10, 40⟩,
  ⟨385, 256, 8, 10, 30⟩,
  ⟨386, 2, 10, 8, 28⟩,
  ⟨386, 128, 8, 10, 28⟩,
  ⟨386, 130, 8, 10, 38⟩,
  ⟨386, 256, 10, 8, 30⟩,
  ⟨386, 258, 10, 10, 40⟩,
  ⟨387, 1, 8, 8, 36⟩,
  ⟨387, 2, 8, 8, 36⟩,
  ⟨387, 128, 8, 8, 36⟩,
  ⟨387, 129, 8, 10, 54⟩,
  ⟨387, 130, 8, 8, 54⟩,
  ⟨387, 256, 8, 8, 36⟩,
  ⟨387, 258, 8, 10, 54⟩,
  ⟨388, 4, 10, 8, 30⟩,
  ⟨388, 128, 10, 10, 30⟩,
  ⟨388, 132, 10, 10, 40⟩,
  ⟨388, 256, 10, 10, 30⟩,
  ⟨388, 260, 8, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range383Keys : erdos1011PriceS10A5L9Range383Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range383Domain 383 6 := by decide +kernel

theorem erdos1011PriceS10A5L9Range383Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range383Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range383 {R J : Nat}
    (hR : 383 ≤ R ∧ R < 389) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range383Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range383Keys erdos1011PriceS10A5L9Range383Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range383
