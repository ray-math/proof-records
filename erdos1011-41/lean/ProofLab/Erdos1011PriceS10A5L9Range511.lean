import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range511Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range511Table : List Erdos1011PriceWitness := [
  ⟨511, 1, 3, 3, 36⟩,
  ⟨511, 2, 3, 3, 36⟩,
  ⟨511, 4, 3, 3, 36⟩,
  ⟨511, 5, 3, 5, 60⟩,
  ⟨511, 8, 3, 3, 36⟩,
  ⟨511, 9, 3, 5, 60⟩,
  ⟨511, 10, 3, 5, 60⟩,
  ⟨511, 16, 3, 3, 36⟩,
  ⟨511, 17, 3, 5, 60⟩,
  ⟨511, 18, 3, 5, 60⟩,
  ⟨511, 20, 3, 5, 60⟩,
  ⟨511, 21, 3, 6, 82⟩,
  ⟨511, 32, 3, 3, 36⟩,
  ⟨511, 33, 3, 5, 60⟩,
  ⟨511, 34, 3, 5, 60⟩,
  ⟨511, 36, 3, 5, 60⟩,
  ⟨511, 37, 3, 6, 81⟩,
  ⟨511, 40, 3, 5, 60⟩,
  ⟨511, 41, 3, 6, 81⟩,
  ⟨511, 42, 3, 6, 82⟩,
  ⟨511, 64, 3, 3, 36⟩,
  ⟨511, 65, 3, 5, 60⟩,
  ⟨511, 66, 3, 5, 60⟩,
  ⟨511, 68, 3, 5, 60⟩,
  ⟨511, 69, 3, 6, 81⟩,
  ⟨511, 72, 3, 5, 60⟩,
  ⟨511, 73, 3, 6, 80⟩,
  ⟨511, 74, 3, 6, 81⟩,
  ⟨511, 80, 3, 5, 60⟩,
  ⟨511, 81, 3, 6, 81⟩,
  ⟨511, 82, 3, 6, 81⟩,
  ⟨511, 84, 3, 6, 82⟩,
  ⟨511, 85, 3, 8, 99⟩,
  ⟨511, 128, 3, 3, 36⟩,
  ⟨511, 129, 3, 5, 60⟩,
  ⟨511, 130, 3, 5, 60⟩,
  ⟨511, 132, 3, 5, 60⟩,
  ⟨511, 133, 3, 6, 82⟩,
  ⟨511, 136, 3, 5, 60⟩,
  ⟨511, 137, 3, 6, 81⟩,
  ⟨511, 138, 3, 6, 81⟩,
  ⟨511, 144, 3, 5, 60⟩,
  ⟨511, 145, 3, 6, 81⟩,
  ⟨511, 146, 3, 6, 80⟩,
  ⟨511, 148, 3, 6, 81⟩,
  ⟨511, 149, 3, 8, 99⟩,
  ⟨511, 160, 3, 5, 60⟩,
  ⟨511, 161, 3, 6, 82⟩,
  ⟨511, 162, 3, 6, 81⟩,
  ⟨511, 164, 3, 6, 81⟩,
  ⟨511, 165, 3, 8, 99⟩,
  ⟨511, 168, 3, 6, 82⟩,
  ⟨511, 169, 3, 8, 99⟩,
  ⟨511, 170, 3, 8, 99⟩,
  ⟨511, 256, 3, 3, 36⟩,
  ⟨511, 258, 3, 5, 60⟩,
  ⟨511, 260, 3, 5, 60⟩,
  ⟨511, 264, 3, 5, 60⟩,
  ⟨511, 266, 3, 6, 82⟩,
  ⟨511, 272, 3, 5, 60⟩,
  ⟨511, 274, 3, 6, 81⟩,
  ⟨511, 276, 3, 6, 81⟩,
  ⟨511, 288, 3, 5, 60⟩,
  ⟨511, 290, 3, 6, 81⟩,
  ⟨511, 292, 3, 6, 80⟩,
  ⟨511, 296, 3, 6, 81⟩,
  ⟨511, 298, 3, 8, 99⟩,
  ⟨511, 320, 3, 5, 60⟩,
  ⟨511, 322, 3, 6, 82⟩,
  ⟨511, 324, 3, 6, 81⟩,
  ⟨511, 328, 3, 6, 81⟩,
  ⟨511, 330, 3, 8, 99⟩,
  ⟨511, 336, 3, 6, 82⟩,
  ⟨511, 338, 3, 8, 99⟩,
  ⟨511, 340, 3, 8, 99⟩,
  ⟨512, 512, 0, 10, 10⟩,
  ⟨513, 1, 10, 8, 18⟩,
  ⟨513, 512, 8, 10, 18⟩,
  ⟨513, 513, 0, 10, 20⟩]

theorem erdos1011PriceS10A5L9Range511Keys : erdos1011PriceS10A5L9Range511Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range511Domain 511 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range511Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range511Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range511 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 514) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range511Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range511Keys erdos1011PriceS10A5L9Range511Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range511
