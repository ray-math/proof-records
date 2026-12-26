import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange995J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 864))
def erdos1011PriceS10A6L5StarRange995J0Table : List Erdos1011PriceWitness := [
  ⟨995, 1, 4, 4, 38⟩,
  ⟨995, 2, 4, 4, 38⟩,
  ⟨995, 32, 4, 4, 38⟩,
  ⟨995, 33, 4, 6, 60⟩,
  ⟨995, 34, 4, 6, 60⟩,
  ⟨995, 64, 4, 4, 38⟩,
  ⟨995, 65, 4, 6, 60⟩,
  ⟨995, 66, 4, 6, 60⟩,
  ⟨995, 96, 4, 6, 60⟩,
  ⟨995, 97, 4, 6, 78⟩,
  ⟨995, 98, 4, 6, 78⟩,
  ⟨995, 128, 4, 4, 38⟩,
  ⟨995, 129, 4, 6, 60⟩,
  ⟨995, 130, 4, 6, 60⟩,
  ⟨995, 160, 4, 6, 60⟩,
  ⟨995, 161, 4, 6, 78⟩,
  ⟨995, 162, 4, 6, 78⟩,
  ⟨995, 192, 4, 6, 60⟩,
  ⟨995, 193, 4, 6, 78⟩,
  ⟨995, 194, 4, 6, 78⟩,
  ⟨995, 224, 4, 8, 78⟩,
  ⟨995, 225, 4, 8, 90⟩,
  ⟨995, 226, 4, 8, 90⟩,
  ⟨995, 256, 4, 4, 38⟩,
  ⟨995, 257, 4, 6, 60⟩,
  ⟨995, 258, 4, 6, 60⟩,
  ⟨995, 288, 4, 6, 60⟩,
  ⟨995, 289, 4, 6, 78⟩,
  ⟨995, 290, 4, 6, 78⟩,
  ⟨995, 320, 4, 6, 60⟩,
  ⟨995, 321, 4, 6, 78⟩,
  ⟨995, 322, 4, 6, 78⟩,
  ⟨995, 352, 4, 8, 78⟩,
  ⟨995, 353, 4, 8, 90⟩,
  ⟨995, 354, 4, 8, 90⟩,
  ⟨995, 384, 4, 6, 60⟩,
  ⟨995, 385, 4, 6, 78⟩,
  ⟨995, 386, 4, 6, 78⟩,
  ⟨995, 416, 4, 8, 78⟩,
  ⟨995, 417, 4, 8, 90⟩,
  ⟨995, 418, 4, 8, 90⟩,
  ⟨995, 448, 4, 8, 78⟩,
  ⟨995, 449, 4, 8, 90⟩,
  ⟨995, 450, 4, 8, 90⟩,
  ⟨995, 480, 3, 10, 88⟩,
  ⟨995, 481, 2, 10, 94⟩,
  ⟨995, 482, 2, 10, 94⟩,
  ⟨995, 512, 4, 4, 38⟩,
  ⟨995, 513, 4, 6, 60⟩,
  ⟨995, 514, 4, 6, 60⟩,
  ⟨995, 544, 4, 6, 60⟩,
  ⟨995, 545, 4, 6, 78⟩,
  ⟨995, 546, 4, 6, 78⟩,
  ⟨995, 576, 4, 6, 60⟩,
  ⟨995, 577, 4, 6, 78⟩,
  ⟨995, 578, 4, 6, 78⟩,
  ⟨995, 608, 4, 8, 78⟩,
  ⟨995, 609, 4, 8, 90⟩,
  ⟨995, 610, 4, 8, 90⟩,
  ⟨995, 640, 4, 6, 60⟩,
  ⟨995, 641, 4, 6, 78⟩,
  ⟨995, 642, 4, 6, 78⟩,
  ⟨995, 672, 4, 8, 78⟩,
  ⟨995, 673, 4, 8, 90⟩,
  ⟨995, 674, 4, 8, 90⟩,
  ⟨995, 704, 4, 8, 78⟩,
  ⟨995, 705, 4, 8, 90⟩,
  ⟨995, 706, 4, 8, 90⟩,
  ⟨995, 736, 3, 10, 88⟩,
  ⟨995, 737, 2, 10, 94⟩,
  ⟨995, 738, 2, 10, 94⟩,
  ⟨995, 768, 4, 6, 60⟩,
  ⟨995, 769, 4, 6, 78⟩,
  ⟨995, 770, 4, 6, 78⟩,
  ⟨995, 800, 4, 8, 78⟩,
  ⟨995, 801, 4, 8, 90⟩,
  ⟨995, 802, 4, 8, 90⟩,
  ⟨995, 832, 4, 8, 78⟩,
  ⟨995, 833, 4, 8, 90⟩,
  ⟨995, 834, 4, 8, 90⟩]

theorem erdos1011PriceS10A6L5StarRange995J0Keys : erdos1011PriceS10A6L5StarRange995J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange995J0Domain 995 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange995J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange995J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange995J0 {R J : Nat}
    (hR : 995 ≤ R ∧ R < 996) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 864)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange995J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange995J0Keys erdos1011PriceS10A6L5StarRange995J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange995J0
