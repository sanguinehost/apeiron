//! The parabolic (`sigma = 0`) streaming state: the `A = I` face of the trichotomy, exact in `i64`.
//!
//! Two cells hold four lanes. Each token adds `(k·v, v)` to `num` and `(k, 1)` to `den`; a query
//! multiplies `(1, q)` by each cell at [`Sigma::Parabolic`] and reads the second slot, which is the
//! numerator and denominator of `(V + q·S) / (N + q·z)`. The caller divides; the read does not
//! round.
//!
//! The Lean specification is `Nous.Model.ParabolicAttention`
//! (`proof/corpus/Nous/Model/ParabolicAttention.lean`): [`Parabolic::push`] is `stateStep`,
//! [`Parabolic::read`] is the cell form of `stateNum`/`stateDen` (`ringMul_query_num`,
//! `ringMul_query_den`), and `parabolic_streaming_exact` states that the streaming read equals the
//! pairwise sums. The module depends on [`crate::cell`] only.
//!
//! The same four lanes carry the hyperbolic face. At `sigma = 1` the roots are `r = ±1`, and
//! [`Parabolic::channel`] reads each cell there: [`Channel::Upper`] is `ringUpper 1`, giving
//! `(S + V, z + N)`; [`Channel::Lower`] is `ringUpper (-1)`, equivalently `ringLower 1`, giving
//! `(S - V, z - N)`. The two channel reads multiply to the norm form,
//! `ringNormForm_eq_upper_mul_lower`.

use crate::cell::{Cell, Sigma};

/// A root of `sigma = 1`: the upper channel at `r = +1` or the lower at `r = -1`.
///
/// `Channel::root` is the `r` that [`Parabolic::channel`] uses, so the enum names which of
/// `ringUpper` and `ringLower` a read is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Channel {
    /// The root `r = +1`, the upper channel `a + b` (`ringUpper`).
    Upper,
    /// The root `r = -1`, the lower channel `a - b` (`ringUpper (-1)`, equivalently `ringLower 1`).
    Lower,
}

impl Channel {
    /// The root this channel reads at: `+1` or `-1`. Its square is `sigma = 1`.
    #[must_use]
    pub const fn root(self) -> i64 {
        match self {
            Self::Upper => 1,
            Self::Lower => -1,
        }
    }
}

/// The four-lane parabolic stream state: `num = (S, V)` and `den = (z, N)`.
///
/// `S = Σ k_i·v_i`, `V = Σ v_i`, `z = Σ k_i` and `N = Σ 1`. The fields are the two cells the Lean
/// state calls `(S, V)` and `(z, N)`; the readout is [`Parabolic::read`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Parabolic {
    /// The numerator cell `(S, V)`: the accumulated `(k·v, v)` token cells.
    pub num: Cell<i64>,
    /// The denominator cell `(z, N)`: the accumulated `(k, 1)` token cells.
    pub den: Cell<i64>,
}

impl Parabolic {
    /// The empty state: `num = (0, 0)` and `den = (0, 0)`.
    pub const ZERO: Self = Self {
        num: Cell { a: 0, b: 0 },
        den: Cell { a: 0, b: 0 },
    };

    /// Add one `(k, v)` token: `num += (k·v, v)` and `den += (k, 1)`.
    ///
    /// Every lane product and sum is checked `i64` arithmetic. `None` is returned on overflow and
    /// the state is left unchanged: all four candidate lanes are computed before any is stored.
    ///
    /// # Complexity
    ///
    /// `O(1)` time and space: one checked multiply and four checked adds.
    #[allow(
        clippy::similar_names,
        reason = "`num_a`/`num_b` and `den_a`/`den_b` name the two lanes of each cell"
    )]
    pub fn push(&mut self, k: i64, v: i64) -> Option<()> {
        let kv = k.checked_mul(v)?;
        let num_a = self.num.a.checked_add(kv)?;
        let num_b = self.num.b.checked_add(v)?;
        let den_a = self.den.a.checked_add(k)?;
        let den_b = self.den.b.checked_add(1)?;
        self.num = Cell::new(num_a, num_b);
        self.den = Cell::new(den_a, den_b);
        Some(())
    }

    /// Read the state against `q`: `(V + q·S, N + q·z)`, the numerator and denominator of the
    /// parabolic attention ratio.
    ///
    /// One [`Cell::checked_mul`] at [`Sigma::Parabolic`] per cell, then the second slot of each
    /// product. The caller divides; the read does not round. `None` on overflow of a lane.
    ///
    /// # Complexity
    ///
    /// `O(1)` time and space: two checked cell multiplies, each a fixed count of scalar steps.
    #[must_use]
    pub fn read(&self, q: i64) -> Option<(i64, i64)> {
        let query = Cell::new(1, q);
        let num = query.checked_mul(Sigma::Parabolic, self.num)?;
        let den = query.checked_mul(Sigma::Parabolic, self.den)?;
        Some((num.b, den.b))
    }

    /// Read both cells at a root of `sigma = 1`: `(S + r·V, z + r·N)`.
    ///
    /// `Upper` gives `ringUpper 1` of each cell; `Lower` gives `ringUpper (-1)`, equivalently
    /// `ringLower 1`. The first lane is the numerator, the second the denominator. On the pushed
    /// pairs the lane is `Σ v_i·(k_i + r)` over `Σ (k_i + r)`; the caller divides. `None` when a
    /// channel leaves `i64` — `Lower` refuses a lane of `i64::MIN`, where `Upper` succeeds.
    ///
    /// # Complexity
    ///
    /// `O(1)` time and space: two checked adds or subtracts.
    #[must_use]
    pub fn channel(&self, channel: Channel) -> Option<(i64, i64)> {
        let (num, den) = match channel {
            Channel::Upper => (
                self.num.a.checked_add(self.num.b)?,
                self.den.a.checked_add(self.den.b)?,
            ),
            Channel::Lower => (
                self.num.a.checked_sub(self.num.b)?,
                self.den.a.checked_sub(self.den.b)?,
            ),
        };
        Some((num, den))
    }
}

#[cfg(test)]
#[allow(
    clippy::similar_names,
    reason = "`num`/`den` and `want_num`/`want_den` are the two readout lanes"
)]
mod tests {
    use super::*;

    /// The pairwise numerator and denominator in `i128`: `Σ (1 + q·k_i)·v_i` and `Σ (1 + q·k_i)`.
    fn pairwise(pairs: &[(i64, i64)], q: i64) -> (i128, i128) {
        let mut num = 0i128;
        let mut den = 0i128;
        for &(k, v) in pairs {
            let score = i128::from(1i64) + i128::from(q) * i128::from(k);
            num += score * i128::from(v);
            den += score;
        }
        (num, den)
    }

    /// The state after pushing every pair in order.
    fn pushed(pairs: &[(i64, i64)]) -> Parabolic {
        let mut st = Parabolic::ZERO;
        for &(k, v) in pairs {
            assert_eq!(st.push(k, v), Some(()));
        }
        st
    }

    /// The pairwise channel lanes in `i128`: `Σ (k_i + r)·v_i` and `Σ (k_i + r)`.
    fn pairwise_channel(pairs: &[(i64, i64)], r: i64) -> (i128, i128) {
        let mut num = 0i128;
        let mut den = 0i128;
        for &(k, v) in pairs {
            let w = i128::from(k) + i128::from(r);
            num += w * i128::from(v);
            den += w;
        }
        (num, den)
    }

    /// Every ordering of `0..n`, generated by Heap's algorithm.
    fn permutations(n: usize) -> Vec<Vec<usize>> {
        fn generate(k: usize, order: &mut [usize], out: &mut Vec<Vec<usize>>) {
            if k <= 1 {
                out.push(order.to_vec());
                return;
            }
            generate(k - 1, order, out);
            let mut i = 0usize;
            while i < k - 1 {
                if k.is_multiple_of(2) {
                    order.swap(i, k - 1);
                } else {
                    order.swap(0, k - 1);
                }
                generate(k - 1, order, out);
                i += 1;
            }
        }
        let mut order: Vec<usize> = (0..n).collect();
        let mut out = Vec::new();
        generate(n, &mut order, &mut out);
        out
    }

    #[test]
    fn empty_state_reads_zero() {
        for q in [0i64, 1, -1, i64::MAX, i64::MIN] {
            assert_eq!(Parabolic::ZERO.read(q), Some((0, 0)), "q {q}");
            assert_eq!(Parabolic::default().read(q), Some((0, 0)), "q {q}");
        }
    }

    #[test]
    fn read_matches_the_pairwise_sums() {
        let pairs = [(2i64, 3i64), (-1, 4), (5, -2), (0, 7), (-3, -6)];
        let st = pushed(&pairs);
        for q in [0i64, 1, -2, 7, 11, -1_000_000] {
            let (want_num, want_den) = pairwise(&pairs, q);
            let (num, den) = st.read(q).expect("no lane leaves i64");
            // Exact pair equality, not ratio equality: a scaled `(c·num, c·den)` must fail.
            assert_eq!(
                (i128::from(num), i128::from(den)),
                (want_num, want_den),
                "q {q}"
            );
        }
    }

    #[test]
    fn read_does_not_divide_by_a_zero_normalizer() {
        let mut st = Parabolic::ZERO;
        assert_eq!(st.push(-1, 5), Some(()));
        assert_eq!(st.read(1), Some((0, 0)), "the normaliser is zero");
    }

    #[test]
    fn channel_roots_square_to_the_hyperbolic_sigma() {
        for channel in [Channel::Upper, Channel::Lower] {
            let r = channel.root();
            assert_eq!(r * r, Sigma::Hyperbolic.value(), "{channel:?}");
        }
        assert_eq!(Channel::Upper.root(), 1);
        assert_eq!(Channel::Lower.root(), -1);
    }

    #[test]
    fn empty_state_reads_zero_on_both_channels() {
        for channel in [Channel::Upper, Channel::Lower] {
            assert_eq!(Parabolic::ZERO.channel(channel), Some((0, 0)));
            assert_eq!(Parabolic::default().channel(channel), Some((0, 0)));
        }
    }

    #[test]
    fn channel_reads_match_the_pairwise_channel_sums() {
        let pairs = [(2i64, 3i64), (-1, 4), (5, -2), (0, 7), (-3, -6)];
        let st = pushed(&pairs);
        for channel in [Channel::Upper, Channel::Lower] {
            let (want_num, want_den) = pairwise_channel(&pairs, channel.root());
            let (num, den) = st.channel(channel).expect("no lane leaves i64");
            // Exact pair equality, as for `read`: a scaled pair must fail.
            assert_eq!(
                (i128::from(num), i128::from(den)),
                (want_num, want_den),
                "{channel:?}"
            );
        }
    }

    #[test]
    fn channel_agrees_with_the_cell_accessors() {
        let st = pushed(&[(2i64, 3i64), (-1, 4), (5, -2)]);
        let (upper_num, upper_den) = st.channel(Channel::Upper).expect("in range");
        assert_eq!(Some(upper_num), st.num.upper(Sigma::Hyperbolic));
        assert_eq!(Some(upper_den), st.den.upper(Sigma::Hyperbolic));
        let (lower_num, lower_den) = st.channel(Channel::Lower).expect("in range");
        assert_eq!(Some(lower_num), st.num.lower(Sigma::Hyperbolic));
        assert_eq!(Some(lower_den), st.den.lower(Sigma::Hyperbolic));
    }

    #[test]
    fn channel_product_is_the_norm_form() {
        let st = pushed(&[(2i64, 3i64), (-1, 4), (5, -2)]);
        let (upper_num, upper_den) = st.channel(Channel::Upper).expect("in range");
        let (lower_num, lower_den) = st.channel(Channel::Lower).expect("in range");
        assert_eq!(
            i128::from(upper_num) * i128::from(lower_num),
            i128::from(st.num.norm_form(Sigma::Hyperbolic))
        );
        assert_eq!(
            i128::from(upper_den) * i128::from(lower_den),
            i128::from(st.den.norm_form(Sigma::Hyperbolic))
        );
    }

    #[test]
    fn channel_refuses_each_overflowing_lane() {
        // `Lower` overflows at a lane of `i64::MIN`; `Upper` reads the same lane.
        let cases = [
            (Cell::new(0, i64::MIN), Cell::new(0, 0), false),
            (Cell::new(0, 0), Cell::new(0, i64::MIN), false),
            (Cell::new(i64::MAX, 1), Cell::new(0, 0), true),
            (Cell::new(0, 0), Cell::new(i64::MAX, 1), true),
        ];
        for (num, den, upper_overflows) in cases {
            let st = Parabolic { num, den };
            if upper_overflows {
                assert_eq!(st.channel(Channel::Upper), None);
                assert!(st.channel(Channel::Lower).is_some());
            } else {
                assert_eq!(st.channel(Channel::Lower), None);
                assert!(st.channel(Channel::Upper).is_some());
            }
        }
    }

    #[test]
    fn permutation_leaves_the_read_bit_identical() {
        let pairs = [(2i64, 3i64), (-1, 4), (5, -2), (0, 7), (-3, -6)];
        let base = pushed(&pairs);
        let perms = permutations(pairs.len());
        assert_eq!(perms.len(), 120);
        let mut perm = 0usize;
        while perm < perms.len() {
            let mut st = Parabolic::ZERO;
            let mut at = 0usize;
            while at < perms[perm].len() {
                let (k, v) = pairs[perms[perm][at]];
                assert_eq!(st.push(k, v), Some(()));
                at += 1;
            }
            for q in [0i64, 1, -2, 11] {
                assert_eq!(
                    st.read(q),
                    base.read(q),
                    "permutation {:?} q {q}",
                    perms[perm]
                );
            }
            perm += 1;
        }
    }

    #[test]
    fn push_refuses_each_overflowing_lane() {
        let cases = [
            (Cell::new(i64::MAX, 0), Cell::new(0, 0), 1i64, 1i64),
            (Cell::new(0, i64::MAX), Cell::new(0, 0), 0, 1),
            (Cell::new(0, 0), Cell::new(i64::MAX, 0), 1, 0),
            (Cell::new(0, 0), Cell::new(0, i64::MAX), 0, 0),
        ];
        for (num, den, k, v) in cases {
            let mut st = Parabolic { num, den };
            let before = st;
            assert_eq!(st.push(k, v), None, "k {k}, v {v}");
            assert_eq!(st, before, "the state changed on a refused push");
        }
    }

    #[test]
    fn read_refuses_each_overflowing_cell() {
        let half = i64::MAX / 2;
        let cases = [
            (Cell::new(half, 2), Cell::new(0, 0)),
            (Cell::new(0, 0), Cell::new(half, 2)),
        ];
        for (num, den) in cases {
            let st = Parabolic { num, den };
            // `1·V + q·S = 2 + 2·(MAX/2) = MAX + 1` leaves `i64` in the overflowing cell.
            assert_eq!(st.read(2), None);
        }
    }

    #[test]
    fn overflowing_read_refuses() {
        let mut st = Parabolic::ZERO;
        assert_eq!(st.push(i64::MAX, 1), Some(()));
        assert_eq!(st.read(0), Some((1, 1)));
        // `(1, 2)·(MAX, 1)` has second slot `1 + 2·MAX`, which leaves `i64` on both cells.
        assert_eq!(st.read(2), None);
    }

    #[test]
    fn overflowing_push_refuses_and_leaves_the_state_unchanged() {
        let mut st = pushed(&[(2i64, 3i64), (-1, 4)]);
        let before = st;
        assert_eq!(st.push(i64::MAX, 2), None);
        assert_eq!(st, before, "the k·v product overflowed");
        assert_eq!(st.push(i64::MIN, -1), None);
        assert_eq!(st, before, "the k·v product overflowed below zero");

        let mut lanes = Parabolic::ZERO;
        assert_eq!(lanes.push(i64::MAX, 1), Some(()));
        let before_lanes = lanes;
        assert_eq!(lanes.push(1, 0), None);
        assert_eq!(lanes, before_lanes, "the den lane sum overflowed");
    }
}
