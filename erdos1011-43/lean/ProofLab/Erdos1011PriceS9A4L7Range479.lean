import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range479Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range479Table : List Erdos1011PriceWitness := [
  ⟨479, 1, 3, 3, 30⟩,
  ⟨479, 2, 3, 3, 30⟩,
  ⟨479, 4, 3, 3, 30⟩,
  ⟨479, 5, 3, 5, 51⟩,
  ⟨479, 8, 3, 3, 30⟩,
  ⟨479, 9, 3, 5, 51⟩,
  ⟨479, 10, 3, 5, 51⟩,
  ⟨479, 16, 3, 1, 29⟩,
  ⟨479, 17, 3, 3, 49⟩,
  ⟨479, 18, 3, 3, 49⟩,
  ⟨479, 20, 3, 3, 49⟩,
  ⟨479, 21, 3, 5, 66⟩,
  ⟨479, 64, 3, 1, 29⟩,
  ⟨479, 66, 3, 3, 49⟩,
  ⟨479, 68, 3, 3, 49⟩,
  ⟨479, 72, 3, 3, 49⟩,
  ⟨479, 74, 3, 5, 66⟩,
  ⟨479, 80, 3, 3, 49⟩,
  ⟨479, 82, 3, 4, 66⟩,
  ⟨479, 84, 3, 4, 66⟩,
  ⟨479, 128, 3, 3, 30⟩,
  ⟨479, 129, 3, 5, 51⟩,
  ⟨479, 130, 3, 5, 51⟩,
  ⟨479, 132, 3, 5, 51⟩,
  ⟨479, 133, 2, 6, 64⟩,
  ⟨479, 136, 3, 5, 51⟩,
  ⟨479, 137, 2, 6, 60⟩,
  ⟨479, 138, 2, 6, 64⟩,
  ⟨479, 144, 3, 3, 49⟩,
  ⟨479, 145, 2, 6, 66⟩,
  ⟨479, 146, 3, 5, 66⟩,
  ⟨479, 148, 3, 5, 66⟩,
  ⟨479, 149, 2, 6, 74⟩,
  ⟨479, 192, 3, 3, 49⟩,
  ⟨479, 194, 3, 5, 66⟩,
  ⟨479, 196, 3, 5, 66⟩,
  ⟨479, 200, 2, 6, 66⟩,
  ⟨479, 202, 2, 6, 74⟩,
  ⟨479, 208, 3, 5, 66⟩,
  ⟨479, 210, 3, 6, 78⟩,
  ⟨479, 212, 3, 6, 78⟩,
  ⟨479, 256, 3, 3, 30⟩,
  ⟨479, 257, 3, 5, 51⟩,
  ⟨479, 258, 3, 5, 51⟩,
  ⟨479, 260, 3, 5, 51⟩,
  ⟨479, 261, 2, 6, 64⟩,
  ⟨479, 264, 3, 5, 51⟩,
  ⟨479, 265, 2, 6, 60⟩,
  ⟨479, 266, 2, 6, 64⟩,
  ⟨479, 272, 3, 3, 49⟩,
  ⟨479, 273, 2, 6, 66⟩,
  ⟨479, 274, 3, 5, 66⟩,
  ⟨479, 276, 3, 5, 66⟩,
  ⟨479, 277, 2, 6, 74⟩,
  ⟨479, 320, 3, 3, 49⟩,
  ⟨479, 322, 3, 5, 66⟩,
  ⟨479, 324, 3, 5, 66⟩,
  ⟨479, 328, 2, 6, 66⟩,
  ⟨479, 330, 2, 6, 74⟩,
  ⟨479, 336, 3, 5, 66⟩,
  ⟨479, 338, 3, 6, 78⟩,
  ⟨479, 340, 3, 6, 78⟩,
  ⟨479, 384, 2, 6, 50⟩,
  ⟨479, 385, 2, 6, 58⟩,
  ⟨479, 386, 2, 6, 60⟩,
  ⟨479, 388, 2, 6, 60⟩,
  ⟨479, 389, 2, 8, 70⟩,
  ⟨479, 392, 2, 6, 58⟩,
  ⟨479, 393, 2, 8, 68⟩,
  ⟨479, 394, 2, 8, 70⟩,
  ⟨479, 400, 2, 6, 62⟩,
  ⟨479, 401, 2, 6, 68⟩,
  ⟨479, 402, 2, 6, 70⟩,
  ⟨479, 404, 2, 6, 70⟩,
  ⟨479, 448, 2, 6, 62⟩,
  ⟨479, 450, 2, 6, 70⟩,
  ⟨479, 452, 2, 6, 70⟩,
  ⟨479, 456, 2, 6, 68⟩,
  ⟨479, 464, 2, 6, 72⟩]

theorem erdos1011PriceS9A4L7Range479Keys : erdos1011PriceS9A4L7Range479Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range479Domain 479 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range479Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range479Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range479 {R J : Nat}
    (hR : 479 ≤ R ∧ R < 480) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range479Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range479Keys erdos1011PriceS9A4L7Range479Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range479
