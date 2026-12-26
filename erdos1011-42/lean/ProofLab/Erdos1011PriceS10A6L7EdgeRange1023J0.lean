import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1023J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 324))
def erdos1011PriceS10A6L7EdgeRange1023J0Table : List Erdos1011PriceWitness := [
  ⟨1023, 1, 2, 2, 20⟩,
  ⟨1023, 2, 2, 2, 20⟩,
  ⟨1023, 4, 2, 2, 20⟩,
  ⟨1023, 5, 2, 4, 40⟩,
  ⟨1023, 8, 2, 2, 20⟩,
  ⟨1023, 9, 2, 4, 40⟩,
  ⟨1023, 10, 2, 4, 40⟩,
  ⟨1023, 16, 2, 2, 20⟩,
  ⟨1023, 17, 2, 4, 40⟩,
  ⟨1023, 18, 2, 4, 40⟩,
  ⟨1023, 20, 2, 4, 40⟩,
  ⟨1023, 21, 2, 6, 60⟩,
  ⟨1023, 32, 2, 2, 20⟩,
  ⟨1023, 33, 2, 4, 40⟩,
  ⟨1023, 34, 2, 4, 40⟩,
  ⟨1023, 36, 2, 4, 40⟩,
  ⟨1023, 37, 2, 6, 60⟩,
  ⟨1023, 40, 2, 4, 40⟩,
  ⟨1023, 41, 2, 6, 60⟩,
  ⟨1023, 42, 2, 6, 60⟩,
  ⟨1023, 64, 2, 2, 20⟩,
  ⟨1023, 66, 2, 4, 40⟩,
  ⟨1023, 68, 2, 4, 40⟩,
  ⟨1023, 72, 2, 4, 40⟩,
  ⟨1023, 74, 2, 6, 60⟩,
  ⟨1023, 80, 2, 4, 40⟩,
  ⟨1023, 82, 2, 6, 60⟩,
  ⟨1023, 84, 2, 6, 60⟩,
  ⟨1023, 128, 2, 2, 20⟩,
  ⟨1023, 129, 2, 4, 40⟩,
  ⟨1023, 130, 2, 4, 40⟩,
  ⟨1023, 132, 2, 4, 40⟩,
  ⟨1023, 133, 2, 6, 60⟩,
  ⟨1023, 136, 2, 4, 40⟩,
  ⟨1023, 137, 2, 6, 60⟩,
  ⟨1023, 138, 2, 6, 60⟩,
  ⟨1023, 144, 2, 4, 40⟩,
  ⟨1023, 145, 2, 6, 60⟩,
  ⟨1023, 146, 2, 6, 60⟩,
  ⟨1023, 148, 2, 6, 60⟩,
  ⟨1023, 149, 2, 6, 80⟩,
  ⟨1023, 160, 2, 4, 40⟩,
  ⟨1023, 161, 2, 6, 60⟩,
  ⟨1023, 162, 2, 6, 60⟩,
  ⟨1023, 164, 2, 6, 60⟩,
  ⟨1023, 165, 2, 6, 80⟩,
  ⟨1023, 168, 2, 6, 60⟩,
  ⟨1023, 169, 2, 6, 80⟩,
  ⟨1023, 170, 2, 6, 80⟩,
  ⟨1023, 192, 2, 4, 40⟩,
  ⟨1023, 194, 2, 6, 60⟩,
  ⟨1023, 196, 2, 6, 60⟩,
  ⟨1023, 200, 2, 6, 60⟩,
  ⟨1023, 202, 2, 6, 80⟩,
  ⟨1023, 208, 2, 6, 60⟩,
  ⟨1023, 210, 2, 6, 80⟩,
  ⟨1023, 212, 2, 6, 80⟩,
  ⟨1023, 256, 2, 2, 20⟩,
  ⟨1023, 257, 2, 4, 40⟩,
  ⟨1023, 258, 2, 4, 40⟩,
  ⟨1023, 260, 2, 4, 40⟩,
  ⟨1023, 261, 2, 6, 60⟩,
  ⟨1023, 264, 2, 4, 40⟩,
  ⟨1023, 265, 2, 6, 60⟩,
  ⟨1023, 266, 2, 6, 60⟩,
  ⟨1023, 272, 2, 4, 40⟩,
  ⟨1023, 273, 2, 6, 60⟩,
  ⟨1023, 274, 2, 6, 60⟩,
  ⟨1023, 276, 2, 6, 60⟩,
  ⟨1023, 277, 2, 6, 80⟩,
  ⟨1023, 288, 2, 4, 40⟩,
  ⟨1023, 289, 2, 6, 60⟩,
  ⟨1023, 290, 2, 6, 60⟩,
  ⟨1023, 292, 2, 6, 60⟩,
  ⟨1023, 293, 2, 6, 80⟩,
  ⟨1023, 296, 2, 6, 60⟩,
  ⟨1023, 297, 2, 6, 80⟩,
  ⟨1023, 298, 2, 6, 80⟩,
  ⟨1023, 320, 2, 4, 40⟩,
  ⟨1023, 322, 2, 6, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange1023J0Keys : erdos1011PriceS10A6L7EdgeRange1023J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1023J0Domain 1023 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1023J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1023J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1023J0 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 324)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1023J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1023J0Keys erdos1011PriceS10A6L7EdgeRange1023J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1023J0
