import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range507Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range507Table : List Erdos1011PriceWitness := [
  ⟨507, 1, 3, 3, 30⟩,
  ⟨507, 2, 3, 1, 29⟩,
  ⟨507, 8, 3, 1, 29⟩,
  ⟨507, 9, 3, 3, 49⟩,
  ⟨507, 10, 3, 3, 49⟩,
  ⟨507, 16, 3, 3, 30⟩,
  ⟨507, 17, 3, 5, 51⟩,
  ⟨507, 18, 3, 3, 49⟩,
  ⟨507, 32, 3, 3, 30⟩,
  ⟨507, 33, 3, 5, 51⟩,
  ⟨507, 34, 3, 3, 49⟩,
  ⟨507, 40, 3, 3, 49⟩,
  ⟨507, 41, 3, 5, 66⟩,
  ⟨507, 42, 3, 4, 66⟩,
  ⟨507, 64, 3, 3, 30⟩,
  ⟨507, 66, 3, 3, 49⟩,
  ⟨507, 72, 3, 3, 49⟩,
  ⟨507, 74, 3, 4, 66⟩,
  ⟨507, 80, 3, 5, 51⟩,
  ⟨507, 82, 3, 5, 66⟩,
  ⟨507, 128, 3, 3, 30⟩,
  ⟨507, 129, 3, 5, 51⟩,
  ⟨507, 130, 3, 3, 49⟩,
  ⟨507, 136, 3, 3, 49⟩,
  ⟨507, 137, 2, 6, 66⟩,
  ⟨507, 138, 3, 5, 66⟩,
  ⟨507, 144, 3, 5, 51⟩,
  ⟨507, 145, 2, 6, 60⟩,
  ⟨507, 146, 2, 6, 66⟩,
  ⟨507, 160, 3, 5, 51⟩,
  ⟨507, 161, 2, 6, 64⟩,
  ⟨507, 162, 3, 5, 66⟩,
  ⟨507, 168, 3, 5, 66⟩,
  ⟨507, 169, 2, 6, 74⟩,
  ⟨507, 170, 3, 6, 78⟩,
  ⟨507, 192, 3, 5, 51⟩,
  ⟨507, 194, 3, 5, 66⟩,
  ⟨507, 200, 3, 5, 66⟩,
  ⟨507, 202, 3, 6, 78⟩,
  ⟨507, 208, 2, 6, 64⟩,
  ⟨507, 210, 2, 6, 74⟩,
  ⟨507, 256, 3, 3, 30⟩,
  ⟨507, 257, 3, 5, 51⟩,
  ⟨507, 258, 3, 3, 49⟩,
  ⟨507, 264, 3, 3, 49⟩,
  ⟨507, 265, 2, 6, 66⟩,
  ⟨507, 266, 3, 5, 66⟩,
  ⟨507, 272, 3, 5, 51⟩,
  ⟨507, 273, 2, 6, 60⟩,
  ⟨507, 274, 2, 6, 66⟩,
  ⟨507, 288, 3, 5, 51⟩,
  ⟨507, 289, 2, 6, 64⟩,
  ⟨507, 290, 3, 5, 66⟩,
  ⟨507, 296, 3, 5, 66⟩,
  ⟨507, 297, 2, 6, 74⟩,
  ⟨507, 298, 3, 6, 78⟩,
  ⟨507, 320, 3, 5, 51⟩,
  ⟨507, 322, 3, 5, 66⟩,
  ⟨507, 328, 3, 5, 66⟩,
  ⟨507, 330, 3, 6, 78⟩,
  ⟨507, 336, 2, 6, 64⟩,
  ⟨507, 338, 2, 6, 74⟩,
  ⟨507, 384, 2, 6, 50⟩,
  ⟨507, 385, 2, 6, 58⟩,
  ⟨507, 386, 2, 6, 62⟩,
  ⟨507, 392, 2, 6, 62⟩,
  ⟨507, 393, 2, 6, 68⟩,
  ⟨507, 394, 2, 6, 72⟩,
  ⟨507, 400, 2, 6, 58⟩,
  ⟨507, 401, 2, 8, 68⟩,
  ⟨507, 402, 2, 6, 68⟩,
  ⟨507, 416, 2, 6, 60⟩,
  ⟨507, 417, 2, 8, 70⟩,
  ⟨507, 418, 2, 6, 70⟩,
  ⟨507, 424, 2, 6, 70⟩,
  ⟨507, 448, 2, 6, 60⟩,
  ⟨507, 450, 2, 6, 70⟩,
  ⟨507, 456, 2, 6, 70⟩,
  ⟨507, 464, 2, 8, 70⟩]

theorem erdos1011PriceS9A4L7Range507Keys : erdos1011PriceS9A4L7Range507Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range507Domain 507 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range507Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range507Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range507 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range507Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range507Keys erdos1011PriceS9A4L7Range507Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range507
