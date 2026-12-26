import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange959J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 421))
def erdos1011PriceS10A7L5EdgeRange959J0Table : List Erdos1011PriceWitness := [
  ⟨959, 1, 3, 3, 36⟩,
  ⟨959, 2, 3, 3, 36⟩,
  ⟨959, 4, 3, 3, 36⟩,
  ⟨959, 5, 3, 5, 60⟩,
  ⟨959, 8, 3, 3, 36⟩,
  ⟨959, 9, 3, 5, 60⟩,
  ⟨959, 10, 3, 5, 60⟩,
  ⟨959, 16, 3, 3, 36⟩,
  ⟨959, 18, 3, 5, 60⟩,
  ⟨959, 20, 3, 5, 60⟩,
  ⟨959, 32, 3, 3, 36⟩,
  ⟨959, 33, 3, 5, 60⟩,
  ⟨959, 34, 3, 5, 60⟩,
  ⟨959, 36, 3, 5, 60⟩,
  ⟨959, 37, 3, 7, 82⟩,
  ⟨959, 40, 3, 5, 60⟩,
  ⟨959, 41, 3, 7, 82⟩,
  ⟨959, 42, 3, 7, 82⟩,
  ⟨959, 48, 3, 5, 60⟩,
  ⟨959, 50, 3, 7, 82⟩,
  ⟨959, 52, 3, 7, 82⟩,
  ⟨959, 128, 3, 3, 36⟩,
  ⟨959, 129, 3, 5, 60⟩,
  ⟨959, 130, 3, 5, 60⟩,
  ⟨959, 132, 3, 5, 60⟩,
  ⟨959, 133, 3, 7, 82⟩,
  ⟨959, 136, 3, 5, 60⟩,
  ⟨959, 137, 3, 7, 82⟩,
  ⟨959, 138, 3, 7, 82⟩,
  ⟨959, 144, 3, 5, 60⟩,
  ⟨959, 146, 3, 7, 82⟩,
  ⟨959, 148, 3, 7, 82⟩,
  ⟨959, 160, 3, 5, 60⟩,
  ⟨959, 161, 3, 7, 82⟩,
  ⟨959, 162, 3, 7, 82⟩,
  ⟨959, 164, 3, 7, 82⟩,
  ⟨959, 165, 3, 8, 101⟩,
  ⟨959, 168, 3, 7, 82⟩,
  ⟨959, 169, 3, 8, 101⟩,
  ⟨959, 170, 3, 8, 101⟩,
  ⟨959, 176, 3, 7, 82⟩,
  ⟨959, 178, 3, 8, 101⟩,
  ⟨959, 180, 3, 8, 101⟩,
  ⟨959, 256, 3, 3, 36⟩,
  ⟨959, 257, 3, 5, 60⟩,
  ⟨959, 258, 3, 5, 60⟩,
  ⟨959, 260, 3, 5, 60⟩,
  ⟨959, 261, 3, 7, 82⟩,
  ⟨959, 264, 3, 5, 60⟩,
  ⟨959, 265, 3, 7, 82⟩,
  ⟨959, 266, 3, 7, 82⟩,
  ⟨959, 272, 3, 5, 60⟩,
  ⟨959, 274, 3, 7, 82⟩,
  ⟨959, 276, 3, 7, 82⟩,
  ⟨959, 288, 3, 5, 60⟩,
  ⟨959, 289, 3, 7, 82⟩,
  ⟨959, 290, 3, 7, 82⟩,
  ⟨959, 292, 3, 7, 82⟩,
  ⟨959, 293, 3, 8, 101⟩,
  ⟨959, 296, 3, 7, 82⟩,
  ⟨959, 297, 3, 8, 101⟩,
  ⟨959, 298, 3, 8, 101⟩,
  ⟨959, 304, 3, 7, 82⟩,
  ⟨959, 306, 3, 8, 101⟩,
  ⟨959, 308, 3, 8, 101⟩,
  ⟨959, 384, 3, 5, 60⟩,
  ⟨959, 385, 3, 7, 82⟩,
  ⟨959, 386, 3, 7, 82⟩,
  ⟨959, 388, 3, 7, 82⟩,
  ⟨959, 389, 3, 8, 101⟩,
  ⟨959, 392, 3, 7, 82⟩,
  ⟨959, 393, 3, 8, 101⟩,
  ⟨959, 394, 3, 8, 101⟩,
  ⟨959, 400, 3, 7, 82⟩,
  ⟨959, 402, 3, 8, 101⟩,
  ⟨959, 404, 3, 8, 101⟩,
  ⟨959, 416, 3, 7, 82⟩,
  ⟨959, 417, 3, 8, 102⟩,
  ⟨959, 418, 3, 8, 102⟩,
  ⟨959, 420, 3, 8, 102⟩]

theorem erdos1011PriceS10A7L5EdgeRange959J0Keys : erdos1011PriceS10A7L5EdgeRange959J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange959J0Domain 959 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange959J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange959J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange959J0 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 421)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange959J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange959J0Keys erdos1011PriceS10A7L5EdgeRange959J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange959J0
