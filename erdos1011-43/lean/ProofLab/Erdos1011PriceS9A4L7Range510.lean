import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range510Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range510Table : List Erdos1011PriceWitness := [
  ⟨510, 2, 3, 1, 29⟩,
  ⟨510, 4, 3, 3, 30⟩,
  ⟨510, 8, 3, 3, 30⟩,
  ⟨510, 10, 3, 3, 49⟩,
  ⟨510, 16, 3, 3, 30⟩,
  ⟨510, 18, 3, 3, 49⟩,
  ⟨510, 20, 3, 5, 51⟩,
  ⟨510, 32, 3, 3, 30⟩,
  ⟨510, 34, 3, 3, 49⟩,
  ⟨510, 36, 3, 5, 51⟩,
  ⟨510, 40, 3, 5, 51⟩,
  ⟨510, 42, 3, 5, 66⟩,
  ⟨510, 64, 3, 1, 29⟩,
  ⟨510, 66, 3, 3, 49⟩,
  ⟨510, 68, 3, 3, 49⟩,
  ⟨510, 72, 3, 3, 49⟩,
  ⟨510, 74, 3, 4, 66⟩,
  ⟨510, 80, 3, 3, 49⟩,
  ⟨510, 82, 3, 4, 66⟩,
  ⟨510, 84, 3, 5, 66⟩,
  ⟨510, 128, 3, 3, 30⟩,
  ⟨510, 130, 3, 3, 49⟩,
  ⟨510, 132, 3, 5, 51⟩,
  ⟨510, 136, 3, 5, 51⟩,
  ⟨510, 138, 3, 5, 66⟩,
  ⟨510, 144, 3, 5, 51⟩,
  ⟨510, 146, 3, 5, 66⟩,
  ⟨510, 148, 2, 6, 64⟩,
  ⟨510, 160, 3, 5, 51⟩,
  ⟨510, 162, 2, 6, 66⟩,
  ⟨510, 164, 2, 6, 60⟩,
  ⟨510, 168, 2, 6, 64⟩,
  ⟨510, 170, 2, 6, 74⟩,
  ⟨510, 192, 3, 3, 49⟩,
  ⟨510, 194, 3, 5, 66⟩,
  ⟨510, 196, 2, 6, 66⟩,
  ⟨510, 200, 3, 5, 66⟩,
  ⟨510, 202, 3, 6, 78⟩,
  ⟨510, 208, 3, 5, 66⟩,
  ⟨510, 210, 3, 6, 78⟩,
  ⟨510, 212, 2, 6, 74⟩,
  ⟨510, 256, 3, 3, 30⟩,
  ⟨510, 258, 3, 3, 49⟩,
  ⟨510, 260, 3, 5, 51⟩,
  ⟨510, 264, 3, 5, 51⟩,
  ⟨510, 266, 3, 5, 66⟩,
  ⟨510, 272, 3, 5, 51⟩,
  ⟨510, 274, 3, 5, 66⟩,
  ⟨510, 276, 2, 6, 64⟩,
  ⟨510, 288, 3, 5, 51⟩,
  ⟨510, 290, 2, 6, 66⟩,
  ⟨510, 292, 2, 6, 60⟩,
  ⟨510, 296, 2, 6, 64⟩,
  ⟨510, 298, 2, 6, 74⟩,
  ⟨510, 320, 3, 3, 49⟩,
  ⟨510, 322, 3, 5, 66⟩,
  ⟨510, 324, 2, 6, 66⟩,
  ⟨510, 328, 3, 5, 66⟩,
  ⟨510, 330, 3, 6, 78⟩,
  ⟨510, 336, 3, 5, 66⟩,
  ⟨510, 338, 3, 6, 78⟩,
  ⟨510, 340, 2, 6, 74⟩,
  ⟨510, 384, 2, 6, 50⟩,
  ⟨510, 386, 2, 6, 62⟩,
  ⟨510, 388, 2, 6, 58⟩,
  ⟨510, 392, 2, 6, 60⟩,
  ⟨510, 394, 2, 6, 70⟩,
  ⟨510, 400, 2, 6, 60⟩,
  ⟨510, 402, 2, 6, 70⟩,
  ⟨510, 404, 2, 8, 70⟩,
  ⟨510, 416, 2, 6, 58⟩,
  ⟨510, 418, 2, 6, 68⟩,
  ⟨510, 420, 2, 8, 68⟩,
  ⟨510, 424, 2, 8, 70⟩,
  ⟨510, 448, 2, 6, 62⟩,
  ⟨510, 450, 2, 6, 72⟩,
  ⟨510, 452, 2, 6, 68⟩,
  ⟨510, 456, 2, 6, 70⟩,
  ⟨510, 464, 2, 6, 70⟩]

theorem erdos1011PriceS9A4L7Range510Keys : erdos1011PriceS9A4L7Range510Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range510Domain 510 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range510Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range510Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range510 {R J : Nat}
    (hR : 510 ≤ R ∧ R < 511) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range510Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range510Keys erdos1011PriceS9A4L7Range510Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range510
