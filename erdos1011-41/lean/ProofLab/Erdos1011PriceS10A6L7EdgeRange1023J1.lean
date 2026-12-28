import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1023J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (324 ≤ J ∧ J < 676))
def erdos1011PriceS10A6L7EdgeRange1023J1Table : List Erdos1011PriceWitness := [
  ⟨1023, 324, 2, 6, 60⟩,
  ⟨1023, 328, 2, 6, 60⟩,
  ⟨1023, 330, 2, 6, 80⟩,
  ⟨1023, 336, 2, 6, 60⟩,
  ⟨1023, 338, 2, 6, 80⟩,
  ⟨1023, 340, 2, 6, 80⟩,
  ⟨1023, 384, 2, 4, 40⟩,
  ⟨1023, 385, 2, 6, 60⟩,
  ⟨1023, 386, 2, 6, 60⟩,
  ⟨1023, 388, 2, 6, 60⟩,
  ⟨1023, 389, 2, 8, 80⟩,
  ⟨1023, 392, 2, 6, 60⟩,
  ⟨1023, 393, 2, 6, 80⟩,
  ⟨1023, 394, 2, 8, 80⟩,
  ⟨1023, 400, 2, 6, 60⟩,
  ⟨1023, 401, 2, 6, 80⟩,
  ⟨1023, 402, 2, 6, 80⟩,
  ⟨1023, 404, 2, 8, 80⟩,
  ⟨1023, 405, 2, 8, 94⟩,
  ⟨1023, 416, 2, 6, 60⟩,
  ⟨1023, 417, 2, 8, 80⟩,
  ⟨1023, 418, 2, 6, 80⟩,
  ⟨1023, 420, 2, 6, 80⟩,
  ⟨1023, 421, 2, 8, 94⟩,
  ⟨1023, 424, 2, 8, 80⟩,
  ⟨1023, 425, 2, 8, 94⟩,
  ⟨1023, 426, 2, 8, 94⟩,
  ⟨1023, 448, 2, 6, 60⟩,
  ⟨1023, 450, 2, 8, 80⟩,
  ⟨1023, 452, 2, 6, 80⟩,
  ⟨1023, 456, 2, 6, 80⟩,
  ⟨1023, 458, 2, 8, 94⟩,
  ⟨1023, 464, 2, 8, 80⟩,
  ⟨1023, 466, 2, 8, 94⟩,
  ⟨1023, 468, 2, 8, 94⟩,
  ⟨1023, 512, 2, 2, 20⟩,
  ⟨1023, 513, 2, 4, 40⟩,
  ⟨1023, 514, 2, 4, 40⟩,
  ⟨1023, 516, 2, 4, 40⟩,
  ⟨1023, 517, 2, 6, 60⟩,
  ⟨1023, 520, 2, 4, 40⟩,
  ⟨1023, 521, 2, 6, 60⟩,
  ⟨1023, 522, 2, 6, 60⟩,
  ⟨1023, 528, 2, 4, 40⟩,
  ⟨1023, 529, 2, 6, 60⟩,
  ⟨1023, 530, 2, 6, 60⟩,
  ⟨1023, 532, 2, 6, 60⟩,
  ⟨1023, 533, 2, 6, 80⟩,
  ⟨1023, 544, 2, 4, 40⟩,
  ⟨1023, 545, 2, 6, 60⟩,
  ⟨1023, 546, 2, 6, 60⟩,
  ⟨1023, 548, 2, 6, 60⟩,
  ⟨1023, 549, 2, 6, 80⟩,
  ⟨1023, 552, 2, 6, 60⟩,
  ⟨1023, 553, 2, 6, 80⟩,
  ⟨1023, 554, 2, 6, 80⟩,
  ⟨1023, 576, 2, 4, 40⟩,
  ⟨1023, 578, 2, 6, 60⟩,
  ⟨1023, 580, 2, 6, 60⟩,
  ⟨1023, 584, 2, 6, 60⟩,
  ⟨1023, 586, 2, 6, 80⟩,
  ⟨1023, 592, 2, 6, 60⟩,
  ⟨1023, 594, 2, 6, 80⟩,
  ⟨1023, 596, 2, 6, 80⟩,
  ⟨1023, 640, 2, 4, 40⟩,
  ⟨1023, 641, 2, 6, 60⟩,
  ⟨1023, 642, 2, 6, 60⟩,
  ⟨1023, 644, 2, 6, 60⟩,
  ⟨1023, 645, 2, 8, 80⟩,
  ⟨1023, 648, 2, 6, 60⟩,
  ⟨1023, 649, 2, 6, 80⟩,
  ⟨1023, 650, 2, 8, 80⟩,
  ⟨1023, 656, 2, 6, 60⟩,
  ⟨1023, 657, 2, 6, 80⟩,
  ⟨1023, 658, 2, 6, 80⟩,
  ⟨1023, 660, 2, 8, 80⟩,
  ⟨1023, 661, 2, 8, 94⟩,
  ⟨1023, 672, 2, 6, 60⟩,
  ⟨1023, 673, 2, 8, 80⟩,
  ⟨1023, 674, 2, 6, 80⟩]

theorem erdos1011PriceS10A6L7EdgeRange1023J1Keys : erdos1011PriceS10A6L7EdgeRange1023J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1023J1Domain 1023 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1023J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1023J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1023J1 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 324 ≤ J ∧ J < 676)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1023J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1023J1Keys erdos1011PriceS10A6L7EdgeRange1023J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1023J1
