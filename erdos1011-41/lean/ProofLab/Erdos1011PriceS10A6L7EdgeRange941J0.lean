import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange941J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 805))
def erdos1011PriceS10A6L7EdgeRange941J0Table : List Erdos1011PriceWitness := [
  ⟨941, 1, 6, 2, 46⟩,
  ⟨941, 4, 6, 4, 48⟩,
  ⟨941, 5, 6, 4, 78⟩,
  ⟨941, 8, 6, 4, 48⟩,
  ⟨941, 9, 6, 4, 76⟩,
  ⟨941, 32, 6, 2, 46⟩,
  ⟨941, 33, 6, 4, 74⟩,
  ⟨941, 36, 6, 4, 76⟩,
  ⟨941, 37, 6, 4, 96⟩,
  ⟨941, 40, 6, 4, 78⟩,
  ⟨941, 41, 6, 4, 96⟩,
  ⟨941, 128, 6, 6, 48⟩,
  ⟨941, 129, 5, 6, 78⟩,
  ⟨941, 132, 5, 6, 79⟩,
  ⟨941, 133, 4, 6, 96⟩,
  ⟨941, 136, 5, 6, 79⟩,
  ⟨941, 137, 4, 6, 94⟩,
  ⟨941, 160, 5, 6, 78⟩,
  ⟨941, 161, 4, 6, 94⟩,
  ⟨941, 164, 4, 6, 94⟩,
  ⟨941, 165, 4, 6, 104⟩,
  ⟨941, 168, 4, 6, 96⟩,
  ⟨941, 169, 4, 6, 104⟩,
  ⟨941, 256, 6, 6, 48⟩,
  ⟨941, 257, 5, 6, 78⟩,
  ⟨941, 260, 5, 6, 79⟩,
  ⟨941, 261, 4, 6, 96⟩,
  ⟨941, 264, 5, 6, 79⟩,
  ⟨941, 265, 4, 6, 94⟩,
  ⟨941, 288, 5, 6, 78⟩,
  ⟨941, 289, 4, 6, 94⟩,
  ⟨941, 292, 4, 6, 94⟩,
  ⟨941, 293, 4, 6, 104⟩,
  ⟨941, 296, 4, 6, 96⟩,
  ⟨941, 297, 4, 6, 104⟩,
  ⟨941, 384, 4, 8, 72⟩,
  ⟨941, 385, 4, 8, 88⟩,
  ⟨941, 388, 4, 8, 88⟩,
  ⟨941, 389, 4, 8, 98⟩,
  ⟨941, 392, 4, 8, 88⟩,
  ⟨941, 393, 4, 8, 96⟩,
  ⟨941, 416, 4, 8, 88⟩,
  ⟨941, 417, 4, 8, 96⟩,
  ⟨941, 420, 4, 8, 96⟩,
  ⟨941, 421, 4, 8, 100⟩,
  ⟨941, 424, 4, 8, 98⟩,
  ⟨941, 425, 4, 8, 100⟩,
  ⟨941, 512, 6, 6, 48⟩,
  ⟨941, 513, 5, 6, 78⟩,
  ⟨941, 516, 5, 6, 79⟩,
  ⟨941, 517, 4, 6, 96⟩,
  ⟨941, 520, 5, 6, 79⟩,
  ⟨941, 521, 4, 6, 94⟩,
  ⟨941, 544, 5, 6, 78⟩,
  ⟨941, 545, 4, 6, 94⟩,
  ⟨941, 548, 4, 6, 94⟩,
  ⟨941, 549, 4, 6, 104⟩,
  ⟨941, 552, 4, 6, 96⟩,
  ⟨941, 553, 4, 6, 104⟩,
  ⟨941, 640, 4, 8, 72⟩,
  ⟨941, 641, 4, 8, 88⟩,
  ⟨941, 644, 4, 8, 88⟩,
  ⟨941, 645, 4, 8, 98⟩,
  ⟨941, 648, 4, 8, 88⟩,
  ⟨941, 649, 4, 8, 96⟩,
  ⟨941, 672, 4, 8, 88⟩,
  ⟨941, 673, 4, 8, 96⟩,
  ⟨941, 676, 4, 8, 96⟩,
  ⟨941, 677, 4, 8, 100⟩,
  ⟨941, 680, 4, 8, 98⟩,
  ⟨941, 681, 4, 8, 100⟩,
  ⟨941, 768, 4, 8, 72⟩,
  ⟨941, 769, 4, 8, 88⟩,
  ⟨941, 772, 4, 8, 88⟩,
  ⟨941, 773, 4, 8, 98⟩,
  ⟨941, 776, 4, 8, 88⟩,
  ⟨941, 777, 4, 8, 96⟩,
  ⟨941, 800, 4, 8, 88⟩,
  ⟨941, 801, 4, 8, 96⟩,
  ⟨941, 804, 4, 8, 96⟩]

theorem erdos1011PriceS10A6L7EdgeRange941J0Keys : erdos1011PriceS10A6L7EdgeRange941J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange941J0Domain 941 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange941J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange941J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange941J0 {R J : Nat}
    (hR : 941 ≤ R ∧ R < 942) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 805)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange941J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange941J0Keys erdos1011PriceS10A6L7EdgeRange941J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange941J0
