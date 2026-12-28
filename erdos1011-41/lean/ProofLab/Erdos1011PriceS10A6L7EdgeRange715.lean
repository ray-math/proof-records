import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange715Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange715Table : List Erdos1011PriceWitness := [
  ⟨715, 1, 6, 8, 48⟩,
  ⟨715, 2, 8, 6, 46⟩,
  ⟨715, 8, 8, 4, 46⟩,
  ⟨715, 9, 6, 8, 74⟩,
  ⟨715, 10, 6, 6, 76⟩,
  ⟨715, 64, 8, 6, 48⟩,
  ⟨715, 66, 6, 6, 76⟩,
  ⟨715, 72, 6, 6, 74⟩,
  ⟨715, 74, 6, 8, 90⟩,
  ⟨715, 128, 6, 8, 48⟩,
  ⟨715, 129, 6, 8, 74⟩,
  ⟨715, 130, 6, 8, 74⟩,
  ⟨715, 136, 6, 8, 74⟩,
  ⟨715, 137, 6, 8, 90⟩,
  ⟨715, 138, 6, 8, 90⟩,
  ⟨715, 192, 6, 8, 74⟩,
  ⟨715, 194, 6, 8, 90⟩,
  ⟨715, 200, 6, 8, 88⟩,
  ⟨715, 202, 6, 8, 96⟩,
  ⟨715, 512, 6, 8, 48⟩,
  ⟨715, 513, 6, 8, 74⟩,
  ⟨715, 514, 6, 8, 74⟩,
  ⟨715, 520, 6, 8, 74⟩,
  ⟨715, 521, 6, 8, 90⟩,
  ⟨715, 522, 6, 8, 90⟩,
  ⟨715, 576, 6, 8, 74⟩,
  ⟨715, 578, 6, 8, 90⟩,
  ⟨715, 584, 6, 8, 88⟩,
  ⟨715, 586, 6, 8, 96⟩,
  ⟨715, 640, 6, 8, 74⟩,
  ⟨715, 641, 4, 10, 86⟩,
  ⟨715, 642, 6, 10, 90⟩,
  ⟨715, 648, 6, 8, 90⟩,
  ⟨715, 649, 4, 10, 92⟩,
  ⟨715, 650, 6, 10, 96⟩,
  ⟨715, 704, 6, 10, 90⟩,
  ⟨715, 706, 4, 10, 96⟩,
  ⟨715, 712, 6, 10, 94⟩,
  ⟨715, 714, 6, 10, 92⟩,
  ⟨716, 4, 8, 8, 40⟩,
  ⟨716, 8, 8, 8, 40⟩,
  ⟨716, 64, 8, 6, 40⟩,
  ⟨716, 68, 8, 8, 64⟩,
  ⟨716, 72, 8, 8, 64⟩,
  ⟨716, 128, 8, 8, 40⟩,
  ⟨716, 132, 8, 8, 68⟩,
  ⟨716, 136, 8, 8, 68⟩,
  ⟨716, 192, 8, 8, 66⟩,
  ⟨716, 196, 6, 10, 78⟩,
  ⟨716, 200, 6, 10, 78⟩,
  ⟨716, 512, 8, 8, 40⟩,
  ⟨716, 516, 8, 8, 68⟩,
  ⟨716, 520, 8, 8, 68⟩,
  ⟨716, 576, 8, 8, 66⟩,
  ⟨716, 580, 6, 10, 78⟩,
  ⟨716, 584, 6, 10, 78⟩,
  ⟨716, 640, 6, 10, 66⟩,
  ⟨716, 644, 6, 10, 76⟩,
  ⟨716, 648, 6, 10, 76⟩,
  ⟨716, 704, 6, 10, 76⟩,
  ⟨716, 708, 6, 10, 76⟩,
  ⟨716, 712, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange715Keys : erdos1011PriceS10A6L7EdgeRange715Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange715Domain 715 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange715Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange715Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange715 {R J : Nat}
    (hR : 715 ≤ R ∧ R < 717) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange715Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange715Keys erdos1011PriceS10A6L7EdgeRange715Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange715
