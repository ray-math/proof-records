import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range511J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (232 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range511J1Table : List Erdos1011PriceWitness := [
  ⟨511, 232, 3, 8, 97⟩,
  ⟨511, 240, 3, 8, 97⟩,
  ⟨511, 256, 3, 3, 36⟩,
  ⟨511, 257, 3, 5, 60⟩,
  ⟨511, 258, 3, 5, 60⟩,
  ⟨511, 260, 3, 5, 60⟩,
  ⟨511, 261, 3, 6, 80⟩,
  ⟨511, 264, 3, 5, 60⟩,
  ⟨511, 265, 3, 6, 80⟩,
  ⟨511, 266, 3, 6, 80⟩,
  ⟨511, 272, 3, 5, 60⟩,
  ⟨511, 274, 3, 6, 80⟩,
  ⟨511, 276, 3, 6, 80⟩,
  ⟨511, 288, 3, 5, 60⟩,
  ⟨511, 289, 3, 6, 80⟩,
  ⟨511, 290, 3, 6, 80⟩,
  ⟨511, 292, 3, 6, 80⟩,
  ⟨511, 293, 3, 8, 97⟩,
  ⟨511, 296, 3, 6, 80⟩,
  ⟨511, 297, 3, 8, 97⟩,
  ⟨511, 298, 3, 8, 97⟩,
  ⟨511, 304, 3, 6, 80⟩,
  ⟨511, 306, 3, 8, 97⟩,
  ⟨511, 308, 3, 8, 97⟩,
  ⟨511, 320, 3, 5, 60⟩,
  ⟨511, 321, 3, 6, 80⟩,
  ⟨511, 322, 3, 6, 80⟩,
  ⟨511, 324, 3, 6, 80⟩,
  ⟨511, 325, 3, 8, 97⟩,
  ⟨511, 328, 3, 6, 80⟩,
  ⟨511, 329, 3, 8, 97⟩,
  ⟨511, 330, 3, 8, 97⟩,
  ⟨511, 336, 3, 6, 80⟩,
  ⟨511, 338, 3, 8, 97⟩,
  ⟨511, 340, 3, 8, 97⟩,
  ⟨511, 352, 3, 6, 80⟩,
  ⟨511, 353, 3, 8, 97⟩,
  ⟨511, 354, 3, 8, 97⟩,
  ⟨511, 356, 3, 8, 97⟩,
  ⟨511, 360, 3, 8, 97⟩,
  ⟨511, 368, 3, 8, 97⟩,
  ⟨511, 384, 3, 5, 60⟩,
  ⟨511, 385, 3, 6, 80⟩,
  ⟨511, 386, 3, 6, 80⟩,
  ⟨511, 388, 3, 6, 80⟩,
  ⟨511, 389, 3, 8, 97⟩,
  ⟨511, 392, 3, 6, 80⟩,
  ⟨511, 393, 3, 8, 97⟩,
  ⟨511, 394, 3, 8, 97⟩,
  ⟨511, 400, 3, 6, 80⟩,
  ⟨511, 402, 3, 8, 97⟩,
  ⟨511, 404, 3, 8, 97⟩,
  ⟨511, 416, 3, 6, 80⟩,
  ⟨511, 417, 3, 8, 97⟩,
  ⟨511, 418, 3, 8, 97⟩,
  ⟨511, 420, 3, 8, 97⟩,
  ⟨511, 424, 3, 8, 97⟩,
  ⟨511, 432, 3, 8, 97⟩,
  ⟨511, 448, 3, 6, 80⟩,
  ⟨511, 449, 3, 8, 97⟩,
  ⟨511, 450, 3, 8, 97⟩,
  ⟨511, 452, 3, 8, 97⟩,
  ⟨511, 456, 3, 8, 97⟩,
  ⟨511, 464, 3, 8, 97⟩,
  ⟨511, 480, 2, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range511J1Keys : erdos1011PriceS10A4L5Range511J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range511J1Domain 511 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range511J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range511J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range511J1 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 232 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range511J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range511J1Keys erdos1011PriceS10A4L5Range511J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range511J1
