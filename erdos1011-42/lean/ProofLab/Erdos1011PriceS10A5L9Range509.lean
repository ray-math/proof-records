import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range509Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range509Table : List Erdos1011PriceWitness := [
  ⟨509, 1, 4, 2, 44⟩,
  ⟨509, 4, 4, 2, 44⟩,
  ⟨509, 5, 4, 4, 70⟩,
  ⟨509, 8, 4, 4, 44⟩,
  ⟨509, 9, 4, 4, 70⟩,
  ⟨509, 16, 4, 4, 44⟩,
  ⟨509, 17, 4, 4, 70⟩,
  ⟨509, 20, 4, 4, 70⟩,
  ⟨509, 21, 4, 6, 90⟩,
  ⟨509, 32, 4, 4, 44⟩,
  ⟨509, 33, 4, 4, 70⟩,
  ⟨509, 36, 4, 4, 70⟩,
  ⟨509, 37, 4, 6, 90⟩,
  ⟨509, 40, 4, 6, 70⟩,
  ⟨509, 41, 4, 6, 90⟩,
  ⟨509, 64, 4, 4, 44⟩,
  ⟨509, 65, 4, 4, 70⟩,
  ⟨509, 68, 4, 4, 70⟩,
  ⟨509, 69, 4, 6, 90⟩,
  ⟨509, 72, 4, 6, 70⟩,
  ⟨509, 73, 4, 6, 90⟩,
  ⟨509, 80, 4, 6, 70⟩,
  ⟨509, 81, 4, 6, 90⟩,
  ⟨509, 84, 4, 6, 90⟩,
  ⟨509, 85, 4, 8, 106⟩,
  ⟨509, 128, 4, 4, 44⟩,
  ⟨509, 129, 4, 4, 70⟩,
  ⟨509, 132, 4, 4, 70⟩,
  ⟨509, 133, 4, 6, 90⟩,
  ⟨509, 136, 4, 6, 70⟩,
  ⟨509, 137, 4, 6, 90⟩,
  ⟨509, 144, 4, 6, 70⟩,
  ⟨509, 145, 4, 6, 90⟩,
  ⟨509, 148, 4, 6, 90⟩,
  ⟨509, 149, 4, 8, 106⟩,
  ⟨509, 160, 4, 6, 70⟩,
  ⟨509, 161, 4, 6, 90⟩,
  ⟨509, 164, 4, 6, 90⟩,
  ⟨509, 165, 4, 8, 106⟩,
  ⟨509, 168, 4, 8, 92⟩,
  ⟨509, 169, 4, 8, 106⟩,
  ⟨509, 256, 4, 4, 44⟩,
  ⟨509, 260, 4, 4, 70⟩,
  ⟨509, 264, 4, 6, 70⟩,
  ⟨509, 272, 4, 6, 70⟩,
  ⟨509, 276, 4, 6, 90⟩,
  ⟨509, 288, 4, 6, 70⟩,
  ⟨509, 292, 4, 6, 90⟩,
  ⟨509, 296, 3, 8, 92⟩,
  ⟨509, 320, 4, 6, 70⟩,
  ⟨509, 324, 4, 6, 90⟩,
  ⟨509, 328, 3, 8, 92⟩,
  ⟨509, 336, 4, 8, 92⟩,
  ⟨509, 340, 4, 8, 106⟩]

theorem erdos1011PriceS10A5L9Range509Keys : erdos1011PriceS10A5L9Range509Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range509Domain 509 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range509Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range509Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range509 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range509Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range509Keys erdos1011PriceS10A5L9Range509Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range509
