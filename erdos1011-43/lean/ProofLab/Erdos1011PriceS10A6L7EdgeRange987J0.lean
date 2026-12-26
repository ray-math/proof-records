import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange987J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 656))
def erdos1011PriceS10A6L7EdgeRange987J0Table : List Erdos1011PriceWitness := [
  ⟨987, 1, 4, 4, 40⟩,
  ⟨987, 2, 4, 2, 40⟩,
  ⟨987, 8, 4, 2, 40⟩,
  ⟨987, 9, 4, 4, 66⟩,
  ⟨987, 10, 4, 4, 66⟩,
  ⟨987, 16, 4, 2, 40⟩,
  ⟨987, 17, 4, 4, 66⟩,
  ⟨987, 18, 4, 4, 64⟩,
  ⟨987, 64, 4, 2, 40⟩,
  ⟨987, 66, 4, 4, 64⟩,
  ⟨987, 72, 4, 4, 64⟩,
  ⟨987, 74, 4, 4, 84⟩,
  ⟨987, 80, 4, 4, 66⟩,
  ⟨987, 82, 4, 4, 84⟩,
  ⟨987, 128, 4, 4, 40⟩,
  ⟨987, 129, 4, 6, 66⟩,
  ⟨987, 130, 4, 4, 66⟩,
  ⟨987, 136, 4, 4, 66⟩,
  ⟨987, 137, 3, 7, 83⟩,
  ⟨987, 138, 4, 6, 86⟩,
  ⟨987, 144, 4, 4, 66⟩,
  ⟨987, 145, 3, 7, 83⟩,
  ⟨987, 146, 4, 6, 84⟩,
  ⟨987, 192, 4, 4, 66⟩,
  ⟨987, 194, 4, 6, 84⟩,
  ⟨987, 200, 4, 6, 84⟩,
  ⟨987, 202, 4, 6, 98⟩,
  ⟨987, 208, 4, 6, 86⟩,
  ⟨987, 210, 4, 6, 98⟩,
  ⟨987, 256, 4, 4, 40⟩,
  ⟨987, 257, 4, 6, 66⟩,
  ⟨987, 258, 4, 4, 66⟩,
  ⟨987, 264, 4, 4, 66⟩,
  ⟨987, 265, 3, 7, 83⟩,
  ⟨987, 266, 4, 6, 86⟩,
  ⟨987, 272, 4, 4, 66⟩,
  ⟨987, 273, 3, 7, 83⟩,
  ⟨987, 274, 4, 6, 84⟩,
  ⟨987, 320, 4, 4, 66⟩,
  ⟨987, 322, 4, 6, 84⟩,
  ⟨987, 328, 4, 6, 84⟩,
  ⟨987, 330, 4, 6, 98⟩,
  ⟨987, 336, 4, 6, 86⟩,
  ⟨987, 338, 4, 6, 98⟩,
  ⟨987, 384, 4, 6, 66⟩,
  ⟨987, 385, 3, 8, 81⟩,
  ⟨987, 386, 3, 7, 83⟩,
  ⟨987, 392, 3, 7, 83⟩,
  ⟨987, 393, 3, 8, 94⟩,
  ⟨987, 394, 3, 8, 97⟩,
  ⟨987, 400, 3, 7, 83⟩,
  ⟨987, 401, 3, 8, 94⟩,
  ⟨987, 402, 3, 7, 94⟩,
  ⟨987, 448, 3, 7, 83⟩,
  ⟨987, 450, 3, 7, 94⟩,
  ⟨987, 456, 3, 7, 94⟩,
  ⟨987, 458, 3, 8, 104⟩,
  ⟨987, 464, 3, 8, 97⟩,
  ⟨987, 466, 3, 8, 104⟩,
  ⟨987, 512, 4, 4, 40⟩,
  ⟨987, 513, 4, 6, 66⟩,
  ⟨987, 514, 4, 4, 66⟩,
  ⟨987, 520, 4, 4, 66⟩,
  ⟨987, 521, 3, 7, 83⟩,
  ⟨987, 522, 4, 6, 86⟩,
  ⟨987, 528, 4, 4, 66⟩,
  ⟨987, 529, 3, 7, 83⟩,
  ⟨987, 530, 4, 6, 84⟩,
  ⟨987, 576, 4, 4, 66⟩,
  ⟨987, 578, 4, 6, 84⟩,
  ⟨987, 584, 4, 6, 84⟩,
  ⟨987, 586, 4, 6, 98⟩,
  ⟨987, 592, 4, 6, 86⟩,
  ⟨987, 594, 4, 6, 98⟩,
  ⟨987, 640, 4, 6, 66⟩,
  ⟨987, 641, 3, 8, 81⟩,
  ⟨987, 642, 3, 7, 83⟩,
  ⟨987, 648, 3, 7, 83⟩,
  ⟨987, 649, 3, 8, 94⟩,
  ⟨987, 650, 3, 8, 97⟩]

theorem erdos1011PriceS10A6L7EdgeRange987J0Keys : erdos1011PriceS10A6L7EdgeRange987J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange987J0Domain 987 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange987J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange987J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange987J0 {R J : Nat}
    (hR : 987 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 656)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange987J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange987J0Keys erdos1011PriceS10A6L7EdgeRange987J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange987J0
