import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange719Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange719Table : List Erdos1011PriceWitness := [
  ⟨719, 1, 6, 6, 42⟩,
  ⟨719, 2, 6, 6, 42⟩,
  ⟨719, 4, 6, 6, 42⟩,
  ⟨719, 5, 4, 6, 72⟩,
  ⟨719, 8, 6, 4, 42⟩,
  ⟨719, 9, 4, 6, 72⟩,
  ⟨719, 10, 4, 6, 72⟩,
  ⟨719, 64, 6, 4, 42⟩,
  ⟨719, 66, 4, 6, 72⟩,
  ⟨719, 68, 4, 6, 72⟩,
  ⟨719, 72, 4, 6, 72⟩,
  ⟨719, 74, 4, 6, 88⟩,
  ⟨719, 128, 6, 6, 42⟩,
  ⟨719, 129, 4, 6, 72⟩,
  ⟨719, 130, 4, 6, 72⟩,
  ⟨719, 132, 4, 6, 72⟩,
  ⟨719, 133, 4, 8, 88⟩,
  ⟨719, 136, 4, 6, 72⟩,
  ⟨719, 137, 4, 8, 88⟩,
  ⟨719, 138, 4, 8, 88⟩,
  ⟨719, 192, 4, 6, 72⟩,
  ⟨719, 194, 4, 8, 88⟩,
  ⟨719, 196, 4, 8, 88⟩,
  ⟨719, 200, 4, 6, 88⟩,
  ⟨719, 202, 4, 8, 98⟩,
  ⟨719, 512, 6, 6, 42⟩,
  ⟨719, 513, 4, 6, 72⟩,
  ⟨719, 514, 4, 6, 72⟩,
  ⟨719, 516, 4, 6, 72⟩,
  ⟨719, 517, 4, 8, 88⟩,
  ⟨719, 520, 4, 6, 72⟩,
  ⟨719, 521, 4, 8, 88⟩,
  ⟨719, 522, 4, 8, 88⟩,
  ⟨719, 576, 4, 6, 72⟩,
  ⟨719, 578, 4, 8, 88⟩,
  ⟨719, 580, 4, 8, 88⟩,
  ⟨719, 584, 4, 6, 88⟩,
  ⟨719, 586, 4, 8, 98⟩,
  ⟨719, 640, 4, 6, 72⟩,
  ⟨719, 641, 4, 8, 88⟩,
  ⟨719, 642, 4, 8, 88⟩,
  ⟨719, 644, 4, 8, 88⟩,
  ⟨719, 645, 4, 10, 100⟩,
  ⟨719, 648, 4, 8, 88⟩,
  ⟨719, 649, 4, 10, 100⟩,
  ⟨719, 650, 4, 10, 100⟩,
  ⟨719, 704, 4, 8, 88⟩,
  ⟨719, 706, 4, 10, 100⟩,
  ⟨719, 708, 4, 10, 100⟩,
  ⟨719, 712, 4, 8, 98⟩,
  ⟨719, 714, 4, 10, 104⟩,
  ⟨720, 16, 10, 6, 38⟩,
  ⟨720, 64, 10, 6, 38⟩,
  ⟨720, 80, 10, 8, 56⟩,
  ⟨720, 128, 8, 10, 40⟩,
  ⟨720, 144, 8, 10, 58⟩,
  ⟨720, 192, 8, 10, 58⟩,
  ⟨720, 208, 8, 10, 60⟩,
  ⟨720, 512, 8, 10, 40⟩,
  ⟨720, 528, 8, 10, 58⟩,
  ⟨720, 576, 8, 10, 58⟩,
  ⟨720, 592, 8, 10, 60⟩,
  ⟨720, 640, 6, 12, 52⟩,
  ⟨720, 656, 6, 12, 56⟩,
  ⟨720, 704, 6, 12, 56⟩,
  ⟨720, 720, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange719Keys : erdos1011PriceS10A6L7EdgeRange719Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange719Domain 719 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange719Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange719Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange719 {R J : Nat}
    (hR : 719 ≤ R ∧ R < 721) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange719Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange719Keys erdos1011PriceS10A6L7EdgeRange719Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange719
