import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range479Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range479Table : List Erdos1011PriceWitness := [
  ⟨479, 1, 4, 4, 44⟩,
  ⟨479, 2, 4, 4, 44⟩,
  ⟨479, 4, 4, 4, 44⟩,
  ⟨479, 5, 4, 6, 70⟩,
  ⟨479, 8, 4, 4, 44⟩,
  ⟨479, 9, 4, 6, 70⟩,
  ⟨479, 10, 4, 6, 70⟩,
  ⟨479, 16, 4, 2, 44⟩,
  ⟨479, 17, 4, 4, 70⟩,
  ⟨479, 18, 4, 4, 70⟩,
  ⟨479, 20, 4, 4, 70⟩,
  ⟨479, 21, 4, 6, 90⟩,
  ⟨479, 64, 4, 2, 44⟩,
  ⟨479, 65, 4, 4, 70⟩,
  ⟨479, 66, 4, 4, 70⟩,
  ⟨479, 68, 4, 4, 70⟩,
  ⟨479, 69, 4, 6, 90⟩,
  ⟨479, 72, 4, 4, 70⟩,
  ⟨479, 73, 4, 6, 90⟩,
  ⟨479, 74, 4, 6, 90⟩,
  ⟨479, 80, 4, 4, 70⟩,
  ⟨479, 81, 4, 6, 90⟩,
  ⟨479, 82, 4, 6, 90⟩,
  ⟨479, 84, 4, 6, 90⟩,
  ⟨479, 85, 4, 8, 106⟩,
  ⟨479, 128, 4, 4, 44⟩,
  ⟨479, 129, 4, 6, 70⟩,
  ⟨479, 130, 4, 6, 70⟩,
  ⟨479, 132, 4, 6, 70⟩,
  ⟨479, 133, 4, 8, 92⟩,
  ⟨479, 136, 4, 6, 70⟩,
  ⟨479, 137, 3, 8, 92⟩,
  ⟨479, 138, 3, 8, 92⟩,
  ⟨479, 144, 4, 4, 70⟩,
  ⟨479, 145, 4, 6, 90⟩,
  ⟨479, 146, 4, 6, 90⟩,
  ⟨479, 148, 4, 6, 90⟩,
  ⟨479, 149, 4, 8, 106⟩,
  ⟨479, 256, 4, 4, 44⟩,
  ⟨479, 258, 4, 6, 70⟩,
  ⟨479, 260, 4, 6, 70⟩,
  ⟨479, 264, 4, 6, 70⟩,
  ⟨479, 266, 4, 8, 92⟩,
  ⟨479, 272, 4, 4, 70⟩,
  ⟨479, 274, 4, 6, 90⟩,
  ⟨479, 276, 4, 6, 90⟩,
  ⟨479, 320, 4, 4, 70⟩,
  ⟨479, 322, 4, 6, 90⟩,
  ⟨479, 324, 4, 6, 90⟩,
  ⟨479, 328, 4, 6, 90⟩,
  ⟨479, 330, 4, 8, 106⟩,
  ⟨479, 336, 4, 6, 90⟩,
  ⟨479, 338, 4, 8, 106⟩,
  ⟨479, 340, 4, 8, 106⟩,
  ⟨480, 32, 8, 8, 36⟩,
  ⟨480, 64, 8, 8, 36⟩,
  ⟨480, 128, 8, 8, 36⟩,
  ⟨480, 160, 8, 10, 54⟩,
  ⟨480, 256, 8, 8, 36⟩,
  ⟨480, 288, 8, 8, 54⟩,
  ⟨480, 320, 8, 10, 54⟩,
  ⟨481, 1, 8, 6, 40⟩,
  ⟨481, 32, 8, 6, 40⟩,
  ⟨481, 33, 8, 8, 64⟩,
  ⟨481, 64, 8, 8, 40⟩,
  ⟨481, 65, 8, 8, 66⟩,
  ⟨481, 128, 8, 8, 40⟩,
  ⟨481, 129, 8, 8, 66⟩,
  ⟨481, 160, 8, 8, 66⟩,
  ⟨481, 161, 6, 10, 78⟩,
  ⟨481, 256, 8, 8, 40⟩,
  ⟨481, 288, 8, 8, 66⟩,
  ⟨481, 320, 6, 10, 66⟩]

theorem erdos1011PriceS10A5L9Range479Keys : erdos1011PriceS10A5L9Range479Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range479Domain 479 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range479Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range479Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range479 {R J : Nat}
    (hR : 479 ≤ R ∧ R < 482) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range479Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range479Keys erdos1011PriceS10A5L9Range479Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range479
