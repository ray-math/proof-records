import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range479Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range479Table : List Erdos1011PriceWitness := [
  ⟨479, 1, 3, 3, 30⟩,
  ⟨479, 2, 3, 3, 30⟩,
  ⟨479, 4, 3, 3, 30⟩,
  ⟨479, 5, 3, 4, 51⟩,
  ⟨479, 8, 3, 3, 30⟩,
  ⟨479, 9, 3, 4, 51⟩,
  ⟨479, 10, 3, 5, 51⟩,
  ⟨479, 16, 3, 1, 29⟩,
  ⟨479, 17, 3, 3, 49⟩,
  ⟨479, 18, 3, 3, 49⟩,
  ⟨479, 20, 3, 3, 49⟩,
  ⟨479, 21, 3, 5, 66⟩,
  ⟨479, 64, 3, 1, 29⟩,
  ⟨479, 65, 3, 3, 49⟩,
  ⟨479, 66, 3, 3, 49⟩,
  ⟨479, 68, 3, 3, 49⟩,
  ⟨479, 69, 3, 5, 66⟩,
  ⟨479, 72, 3, 3, 49⟩,
  ⟨479, 73, 2, 4, 64⟩,
  ⟨479, 74, 2, 6, 66⟩,
  ⟨479, 80, 3, 3, 49⟩,
  ⟨479, 81, 3, 4, 65⟩,
  ⟨479, 82, 3, 4, 65⟩,
  ⟨479, 84, 3, 4, 66⟩,
  ⟨479, 85, 3, 6, 78⟩,
  ⟨479, 128, 3, 3, 30⟩,
  ⟨479, 129, 3, 5, 51⟩,
  ⟨479, 130, 3, 4, 51⟩,
  ⟨479, 132, 3, 4, 51⟩,
  ⟨479, 133, 2, 6, 64⟩,
  ⟨479, 136, 2, 6, 50⟩,
  ⟨479, 137, 2, 6, 60⟩,
  ⟨479, 138, 2, 6, 60⟩,
  ⟨479, 144, 3, 3, 49⟩,
  ⟨479, 145, 2, 6, 66⟩,
  ⟨479, 146, 2, 4, 64⟩,
  ⟨479, 148, 2, 6, 66⟩,
  ⟨479, 149, 2, 6, 74⟩,
  ⟨479, 256, 3, 3, 30⟩,
  ⟨479, 258, 3, 4, 51⟩,
  ⟨479, 260, 3, 4, 50⟩,
  ⟨479, 264, 3, 4, 51⟩,
  ⟨479, 266, 2, 6, 64⟩,
  ⟨479, 272, 3, 3, 49⟩,
  ⟨479, 274, 3, 5, 66⟩,
  ⟨479, 276, 3, 4, 66⟩,
  ⟨479, 320, 3, 3, 49⟩,
  ⟨479, 322, 3, 5, 66⟩,
  ⟨479, 324, 3, 4, 66⟩,
  ⟨479, 328, 2, 6, 66⟩,
  ⟨479, 330, 2, 6, 74⟩,
  ⟨479, 336, 3, 4, 66⟩,
  ⟨479, 338, 3, 6, 78⟩,
  ⟨479, 340, 3, 6, 78⟩,
  ⟨480, 32, 6, 6, 28⟩,
  ⟨480, 64, 6, 6, 28⟩,
  ⟨480, 128, 6, 6, 28⟩,
  ⟨480, 160, 6, 8, 42⟩,
  ⟨480, 256, 6, 6, 28⟩,
  ⟨480, 288, 6, 6, 42⟩,
  ⟨480, 320, 6, 8, 42⟩,
  ⟨481, 1, 6, 4, 30⟩,
  ⟨481, 32, 6, 4, 30⟩,
  ⟨481, 33, 6, 6, 48⟩,
  ⟨481, 64, 6, 6, 30⟩,
  ⟨481, 65, 6, 6, 50⟩,
  ⟨481, 128, 6, 6, 30⟩,
  ⟨481, 129, 6, 6, 50⟩,
  ⟨481, 160, 6, 6, 50⟩,
  ⟨481, 161, 4, 8, 60⟩,
  ⟨481, 256, 6, 6, 30⟩,
  ⟨481, 288, 6, 6, 50⟩,
  ⟨481, 320, 4, 8, 50⟩]

theorem erdos1011PriceS9A4L9Range479Keys : erdos1011PriceS9A4L9Range479Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range479Domain 479 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range479Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range479Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range479 {R J : Nat}
    (hR : 479 ≤ R ∧ R < 482) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range479Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range479Keys erdos1011PriceS9A4L9Range479Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range479
